module

public import Erdos408.Graph.Pairing
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Reindexing the groups

`GraphTransference` takes its groups indexed by any `Fintype ι`; upstream
indexes them by `Fin count`. Along an equivalence `e : ι ≃ κ`, the physical
norm (`physicalNormSq_reindex`) and the pattern pairing
(`patternPairing_reindex`) are unchanged when the groups, the free slots, and
the kernel's arguments are transported.
-/

@[expose] public section

namespace Erdos408.Graph

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (e : ι ≃ κ)

section
variable (P : ι → Finset ℕ)

/-- Lists are physical exactly when their transports are. -/
lemma mem_physicalLists_reindex {M n : ℕ}
    (p : κ → Fin M → ℕ) :
    p ∈ physicalLists (fun k => P <| e.symm k) M n ↔
      (fun g => p <| e g) ∈ physicalLists P M n := by
  simp only [physicalLists, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr ?_ ?_
  · exact e.forall_congr_right (q := fun k => ∀ i, p k i ∈ P (e.symm k)) |>.symm.trans
      <| by simp
  · exact e.forall_congr_right (q := fun k => Function.Injective (p k) ∧ ∀ i, p k i ∣ n) |>.symm

/-- Auxiliary labels are those of the original groups, transported. -/
lemma mem_auxLabels_reindex {J : ℕ} (C : ι → Finset (Fin J))
    (a : κ → Fin J → ℕ) :
    a ∈ auxLabels (fun k => P <| e.symm k) (fun k => C <| e.symm k) ↔
      (fun g => a <| e g) ∈ auxLabels P C := by
  simp only [auxLabels, Fintype.mem_piFinset]
  grind

end

omit [DecidableEq ι] [DecidableEq κ] in
/-- The edge product of transported lists. -/
lemma edgeProduct_reindex {J : ℕ} (C : ι → Finset (Fin J))
    (p : κ → Fin (J + 1) → ℕ) (a : κ → Fin J → ℕ) :
    edgeProduct (fun k => C <| e.symm k) p a =
      edgeProduct C (fun g => p <| e g) fun g => a <| e g := by
  unfold edgeProduct
  rw [← Equiv.prod_comp e]
  simp only [Equiv.symm_apply_apply]

variable (P : ι → Finset ℕ)

omit [DecidableEq ι] [DecidableEq κ] in
/-- `ω` is unchanged by reindexing. -/
lemma groupPrimeCount_reindex (n : ℕ) :
    groupPrimeCount (fun k => P <| e.symm k) n = groupPrimeCount P n := by
  exact Equiv.sum_comp e.symm fun g => primeCount (P g) n

/-- The physical norm is unchanged by reindexing. -/
lemma physicalNormSq_reindex (M : ℕ) (S : Finset ℕ)
    (f : ℕ → ℂ) :
    physicalNormSq (fun k => P <| e.symm k) M S f = physicalNormSq P M S f := by
  unfold physicalNormSq
  refine Finset.sum_congr rfl fun n _ => ?_
  have hcard : (physicalLists (fun k => P <| e.symm k) M n).card = (physicalLists P M n).card :=
    Finset.card_nbij' (fun p g => p <| e g) (fun p k => p <| e.symm k)
      (fun p hp => mem_physicalLists_reindex e P p |>.mp hp)
      (fun p hp => mem_physicalLists_reindex e P _ |>.mpr <| by simpa using hp)
      (fun p _ => by simp) fun p _ => by simp
  rw [hcard, Equiv.prod_comp e.symm fun g => (harmonicMass <| P g)⁻¹ ^ M]

/-- The pattern pairing is unchanged by reindexing. -/
lemma patternPairing_reindex (q₀ : ℝ) {J : ℕ}
    (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing (fun k => P <| e.symm k) q₀ (fun k => C <| e.symm k)
        (fun p p' a => K (fun g => p <| e g) (fun g => p' <| e g) fun g => a <| e g) ζ S f g =
      patternPairing P q₀ C K ζ S f g := by
  unfold patternPairing
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_nbij' (fun p g => p <| e g) (fun p k => p <| e.symm k)
    (fun p hp => mem_physicalLists_reindex e P p |>.mp hp)
    (fun p hp => mem_physicalLists_reindex e P _ |>.mpr <| by simpa using hp)
    (fun p _ => by simp) (fun p _ => by simp) fun p hp => ?_
  refine Finset.sum_nbij' (fun a g => a <| e g) (fun a k => a <| e.symm k)
    (fun a ha => mem_auxLabels_reindex e P C a |>.mp ha)
    (fun a ha => mem_auxLabels_reindex e P C _ |>.mpr <| by simpa using ha)
    (fun a _ => by simp) (fun a _ => by simp) fun a ha => ?_
  rw [edgeProduct_reindex]
  refine Finset.sum_nbij' (fun p' g => p' <| e g) (fun p' k => p' <| e.symm k)
    (fun p' hp' => ?_) (fun p' hp' => ?_) (fun p' _ => by simp) (fun p' _ => by simp)
    fun p' hp' => ?_
  · rw [Finset.mem_filter] at hp' ⊢
    refine ⟨mem_physicalLists_reindex e P p' |>.mp hp'.1, fun h => ?_⟩
    simpa using hp'.2 <| e h
  · rw [Finset.mem_filter] at hp' ⊢
    refine ⟨mem_physicalLists_reindex e P _ |>.mpr <| by simpa using hp'.1, fun k => ?_⟩
    simpa using hp'.2 <| e.symm k
  · rw [groupPrimeCount_reindex, groupPrimeCount_reindex, Fintype.card_congr e]
    congr 3
    rw [← Equiv.prod_comp e]
    simp only [Equiv.symm_apply_apply]

end

/-!
# The family conclusion of `GraphTransference`

`FamilyBound` is the conclusion of `GraphTransference` for given groups at
scale `x`: a family of comparison patterns with the transferred pairing
bound. It transports along a reindexing of the groups (`FamilyBound.reindex`),
so it suffices to construct it for groups indexed by `Fin n`.
-/

section

/-- The conclusion of `GraphTransference` for the groups `P` with big groups
`big`, at scale `x`. -/
def FamilyBound (q₀ : ℝ) (m₀ J : ℕ) (C₁ C E C₃ C₄ x : ℝ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι) : Prop :=
  ∃ (N : ℕ) (A B : Fin N → ι → Finset (Fin J)) (β : Fin N → ℂ)
    (φ φ' ψ ψ' : Fin N → ℕ → ℂ) (U U' : Fin N → ℝ),
    -- the comparison patterns
    (∀ ν g, Disjoint (A ν g) (B ν g) ∧ (A ν g ∪ B ν g).card ≤ m₀) ∧
    (∀ ν, ∀ g ∉ big, A ν g = ∅ ∧ B ν g = ∅) ∧
    (∀ ν, (∃ g, A ν g |>.Nonempty) ∧ ∃ g, B ν g |>.Nonempty) ∧
    (∀ ν n, ‖φ ν n‖ ≤ 1 ∧ ‖φ' ν n‖ ≤ 1 ∧ ‖ψ ν n‖ ≤ 1 ∧ ‖ψ' ν n‖ ≤ 1) ∧
    (∀ ν n, φ ν n ≠ 0 → U ν ≤ n ∧ n ≤ Real.exp 1 * U ν) ∧
    (∀ ν n, φ' ν n ≠ 0 → U' ν ≤ n ∧ n ≤ Real.exp 1 * U' ν) ∧
    ∑ ν, ‖β ν‖ ≤ Real.log x ^ C₁ ∧
    -- the transferred pairing
    ∀ ζ : ℝ, |ζ| ≤ Real.log x ^ C₄ → ∀ X : ℝ, √x ≤ X → X ≤ x ^ 2 →
      ∀ (S S' : Finset ℕ) (f g : ℕ → ℂ), (∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) →
        (∀ n, ‖f n‖ ≤ 1) → (∀ n ∉ S', g n = 0) →
        physicalNormSq P (J + 1) S f ≤ X * Real.log x ^ (2 * C₃) →
        physicalNormSq P (J + 1) S' g ≤ X * Real.log x ^ (2 * C₃) →
        ‖patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) ζ S f g +
            ∑ ν, patternPairing P q₀ (fun h => A ν h ∪ B ν h)
              (fun p p' a => β ν * φ ν (slotProduct (A ν) a) * φ' ν (slotProduct (B ν) a) *
                ψ ν (slotProduct (A ν) fun h i => p' h i.castSucc) *
                ψ' ν (slotProduct (B ν) fun h i => p h i.castSucc)) ζ S f g‖ ≤
          C * X * Real.log x ^ (-E + 2 * C₃)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (e : ι ≃ κ)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The slot product of transported slots and labels. -/
lemma slotProduct_reindex {J : ℕ} (A : κ → Finset (Fin J)) (a : ι → Fin J → ℕ) :
    slotProduct (fun g => A <| e g) a = slotProduct A fun k => a <| e.symm k := by
  unfold slotProduct
  rw [← Equiv.prod_comp e]
  simp

/-- `FamilyBound` for the reindexed groups gives it for the original ones. -/
lemma FamilyBound.reindex {q₀ : ℝ} {m₀ J : ℕ} {C₁ C E C₃ C₄ x : ℝ}
    {P : ι → Finset ℕ} {big : Finset ι}
    (h : FamilyBound q₀ m₀ J C₁ C E C₃ C₄ x (fun k => P <| e.symm k) <| big.map e.toEmbedding) :
    FamilyBound q₀ m₀ J C₁ C E C₃ C₄ x P big := by
  obtain ⟨N, A, B, β, φ, φ', ψ, ψ', U, U', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  refine ⟨N, fun ν g => A ν <| e g, fun ν g => B ν <| e g, β, φ, φ', ψ, ψ', U, U',
    fun ν g => h₁ ν <| e g, fun ν g hg => h₂ ν (e g) <| by simpa using hg, fun ν => ?_,
    h₄, h₅, h₆, h₇, ?_⟩
  · obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h₃ ν
    exact ⟨⟨e.symm g, by simpa using hg⟩, ⟨e.symm g', by simpa using hg'⟩⟩
  intro ζ hζ X hX₁ hX₂ S S' f g hS hf hg hnf hng
  have := h₈ ζ hζ X hX₁ hX₂ S S' f g hS hf hg (by rwa [physicalNormSq_reindex])
    <| by rwa [physicalNormSq_reindex]
  rw [← patternPairing_reindex e P q₀ (fun _ => (∅ : Finset (Fin J)))
    (fun _ _ _ => 1) ζ S f g]
  convert this using 4 with ν
  rw [← patternPairing_reindex e]
  simp only [Equiv.apply_symm_apply, slotProduct_reindex]

end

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

/-! ### The two blocks -/

section
open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G : PrimeGroups} {J m : ℕ}

/-- The block of a group: upstream's block for big groups, `true` otherwise. -/
def side (block : G.BigGroup → Bool) (g : G.Group) : Bool :=
  if hg : G.big g = true then block ⟨g, hg⟩ else true

section
variable (ν : Pattern G J 1 m) (block : G.BigGroup → Bool)

section
variable (s : Bool)

/-- The changed slots of `ν` in the groups of block `s`. -/
def blockSlots (g : G.Group) :
    Finset <| Fin J :=
  if side block g = s then ν.changed g else ∅

/-- The products over big groups of block `s` are slot products over
`blockSlots`. -/
lemma prod_block_eq (x : Fin G.count → Fin J → ℕ) :
    ∏ g : G.BigGroup, ∏ i : Fin J, (if block g = s ∧ i ∈ ν.changed g.val then x g i else 1) =
      slotProduct (blockSlots ν block s) x := by
  unfold slotProduct
  rw [← Fintype.prod_subtype_mul_prod_subtype (G.big · = true)]
  rw [show ∏ g : {g : G.Group // ¬ G.big g = true}, ∏ i ∈ blockSlots ν block s g.val,
      x g i = 1 by
    refine Finset.prod_eq_one fun g _ => ?_
    have : ν.changed g.val = ∅ := ν.small g.val <| by simpa using g.property
    simp [blockSlots, this], mul_one]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hside : side block g.val = block g := by simp [side, g.property]
  by_cases hb : block g = s
  · simp only [blockSlots, hside, hb, true_and, ite_true]
    simp
  · simp [blockSlots, hside, hb]

/-- Upstream's selected product of the auxiliary labels is the slot product of
their trimmed values. -/
lemma selectedProduct_eq (u : G.Aux J) :
    selectedProduct ν block s (fun g => u g.val) =
      slotProduct (blockSlots ν block s) (trim ν.changed u) := by
  rw [selectedProduct, ← prod_block_eq]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases h : block g = s ∧ i ∈ ν.changed g.val
  · rw [ite_eq_left h, ite_eq_left h, trim, ite_eq_left h.2]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Upstream's selected endpoint is the slot product of the label values. -/
lemma selectedEndpoint_eq (a : G.Labels <| J + 1) :
    selectedEndpoint ν block s (G.restrictBig a) =
      slotProduct (blockSlots ν block s) fun h i => vals a h i.castSucc := by
  rw [selectedEndpoint, ← prod_block_eq]
  rfl

end

/-- The block slots are disjoint and cover the changed slots. -/
lemma blockSlots_disjoint_union (g : G.Group) :
    Disjoint (blockSlots ν block false g) (blockSlots ν block true g) ∧
      blockSlots ν block false g ∪ blockSlots ν block true g = ν.changed g := by
  cases h : side block g <;> simp [blockSlots, h]

end

/-! ### Good cells -/

section
variable (ν : Pattern G J 1 m)

/-- The cells of mass at least `ξ` for the selected product of block `s`. -/
noncomputable def goodCells (block : G.BigGroup → Bool) (s : Bool)
    (h ξ : ℝ) : Finset ℤ :=
  (Finset.univ.image fun u : G.BigAux J => cell h <| selectedProduct ν block s u).filter
    fun j => ξ ≤ selectedCellMass ν block s h j

/-- The auxiliary mass of the big groups is a probability. -/
lemma sum_bigAuxMass (hV : ∀ g, G.V g ≠ 0) :
    ∑ u : G.BigAux J, ν.bigAuxMass u = 1 := by
  unfold Pattern.bigAuxMass
  calc _ = ∏ g : G.BigGroup, ∑ y : Fin J → G.Prime g.val, ∏ i, G.mu g.val (y i) := by
        convert (Fintype.prod_sum fun (g : G.BigGroup) (y : Fin J → G.Prime g.val) =>
          ∏ i, G.mu g.val (y i)).symm
    _ = 1 := by
        refine Finset.prod_eq_one fun g _ => ?_
        rw [← Fintype.prod_sum fun i (y : G.Prime g.val) => G.mu g.val y]
        refine Finset.prod_eq_one fun i _ => ?_
        have hsum : ∑ y : G.Prime g.val, G.mu g.val y =
            ∑ p ∈ G.primes g.val, (G.V g.val * p)⁻¹ :=
          Finset.sum_coe_sort (G.primes g.val) fun p : ℕ => (G.V g.val * p)⁻¹
        rw [hsum]
        simp_rw [mul_inv]
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ <| hV g.val

/-- The selected cell masses are nonnegative. -/
lemma selectedCellMass_nonneg (block : G.BigGroup → Bool) (s : Bool)
    (h : ℝ) (j : ℤ) : 0 ≤ selectedCellMass ν block s h j := by
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr <| mul_nonneg (Finset.sum_nonneg fun p _ => by positivity) <| by positivity
  · exact le_rfl

end

/-- A cell of positive mass is the cell of some selected product. -/
lemma mem_image_of_selectedCellMass_pos {ν : Pattern G J 1 m} {block : G.BigGroup → Bool}
    {s : Bool} {h : ℝ} {j : ℤ} (hj : 0 < selectedCellMass ν block s h j) :
    j ∈ Finset.univ.image fun u : G.BigAux J => cell h <| selectedProduct ν block s u := by
  by_contra hc
  refine hj.ne' <| Finset.sum_eq_zero fun u _ => ite_eq_right fun hu => hc ?_
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩

/-- There are at most `ξ⁻¹` good cells. -/
lemma card_goodCells_le (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (s : Bool)
    {h ξ : ℝ} (hξ : 0 < ξ) (hV : ∀ g, G.V g ≠ 0) :
    ((goodCells ν block s h ξ).card : ℝ) ≤ ξ⁻¹ := by
  -- the cell masses over the image of the selected product sum to one
  have hsum : ∑ j ∈ Finset.univ.image fun u : G.BigAux J => cell h <| selectedProduct ν block s u,
      selectedCellMass ν block s h j = 1 := by
    rw [← sum_bigAuxMass ν hV]
    unfold selectedCellMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left <| Finset.mem_image_of_mem _ <| Finset.mem_univ u]
  have hle : (goodCells ν block s h ξ).card • ξ ≤ 1 := by
    refine (Finset.card_nsmul_le_sum _ _ _ fun j hj => (Finset.mem_filter.mp hj).2).trans ?_
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => selectedCellMass_nonneg ν block s h j
  rw [nsmul_eq_mul] at hle
  rw [← one_div, le_div_iff₀ hξ]
  exact hle

/-! ### The cell-character expansion -/

section
variable (h : ℝ) {Q : ℕ} (j : ℤ) (χ : CharacterIndex Q) (n : ℕ)

/-- The auxiliary factor of a kernel term: `[D > 0, cell D = j] χ̄(D)`. -/
noncomputable def cellTest : ℂ :=
  if 0 < n ∧ cell h n = j then star <| charValue χ n else 0

/-- The mark factor of a kernel term: `[cell X = j] χ(X)`. -/
noncomputable def cellMark : ℂ :=
  if cell h n = j then charValue χ n else 0

end

/-- For `D > 0`, the selected kernel is the sum over good cells `j` and
characters `χ` of `v_j⁻¹ [cell D = j] χ̄(D) [cell X = j] χ(X)`. -/
lemma selectedKernel_eq_sum (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (s : Bool)
    (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ) {D : ℕ} (hD : 0 < D) (X : ℕ) :
    selectedKernel ν block s Q h ξ D X =
      ∑ j ∈ goodCells ν block s h ξ, ∑ χ ∈ primitiveCharacters Q,
        ((selectedCellMass ν block s h j)⁻¹ : ℂ) * (cellTest h j χ D * cellMark h j χ X) := by
  unfold selectedKernel
  dsimp only
  by_cases hc : cell h D = cell h X ∧ ξ ≤ selectedCellMass ν block s h (cell h X)
  · rw [ite_eq_left hc]
    have hmem : cell h X ∈ goodCells ν block s h ξ := Finset.mem_filter.mpr
      ⟨mem_image_of_selectedCellMass_pos <| hξ.trans_le hc.2, hc.2⟩
    rw [Finset.sum_eq_single_of_mem _ hmem fun j _ hj =>
      Finset.sum_eq_zero fun χ _ => by simp [cellMark, Ne.symm hj], Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp [cellTest, cellMark, hD, hc.1]
  · rw [ite_eq_right hc]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun χ _ => ?_).symm
    unfold cellTest cellMark
    by_cases h₁ : cell h X = j
    · have h₂ : ¬ cell h D = j := fun h₂ =>
        hc ⟨h₂.trans h₁.symm, h₁ ▸ (Finset.mem_filter.mp hj).2⟩
      simp [h₂]
    · simp [h₁]

/-- A cell of log-width `h ≤ 1` lies in `[U, eU]`, `U = e^{jh}`. -/
lemma mem_cell {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1) {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hj : cell h n = j) :
    Real.exp (j * h) ≤ n ∧ (n : ℝ) ≤ Real.exp 1 * Real.exp (j * h) := by
  have h₁ := Int.floor_le <| Real.log n / h
  have h₂ := Int.lt_floor_add_one <| Real.log n / h
  rw [show ⌊Real.log n / h⌋ = j from hj] at h₁ h₂
  rw [le_div_iff₀ hh₀] at h₁
  rw [div_lt_iff₀ hh₀] at h₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact le_of_le_of_eq (Real.exp_le_exp.mpr h₁) <| Real.exp_log hn'
  · exact le_of_eq_of_le (Real.exp_log hn').symm <| le_of_le_of_eq (Real.exp_le_exp.mpr <| by nlinarith) <| Real.exp_add _ _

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

/-- There are at most `Q²` primitive characters of modulus at most `Q`. -/
lemma card_primitiveCharacters_le (Q : ℕ) : (primitiveCharacters Q).card ≤ Q ^ 2 := by
  calc _ ≤ _ :=
        Finset.card_filter_le _ _ |>.trans_eq Finset.card_univ
    _ ≤ ∑ _r : Fin Q, Q :=
      le_of_eq_of_le Fintype.card_sigma <| Finset.sum_le_sum fun r _ => by
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        exact Nat.totient_le _ |>.trans r.isLt
    _ = _ := by simp [sq]

/-! ### Each term costs at most the pattern's supremum -/

variable (ν : Pattern G J 1 m) (block : G.BigGroup → Bool)

/-- On the diagonal `D = X` in a good cell, the selected kernel has norm at
least `v_j⁻¹`: the character of modulus `1` contributes `1`. -/
lemma inv_le_norm_selectedKernel
    (s : Bool) {Q : ℕ} (hQ : 0 < Q) {h ξ : ℝ} {j : ℤ} (hj : j ∈ goodCells ν block s h ξ)
    {D : ℕ} (hD : cell h D = j) :
    (selectedCellMass ν block s h j)⁻¹ ≤ ‖selectedKernel ν block s Q h ξ D D‖ := by
  unfold selectedKernel
  dsimp only
  rw [hD, ite_eq_left ⟨rfl, Finset.mem_filter.mp hj |>.2⟩]
  have hsum : ∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ D =
      ((∑ χ ∈ primitiveCharacters Q, ‖charValue χ D‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  -- the character of modulus `1`
  let χ₁ : CharacterIndex Q := ⟨⟨0, hQ⟩, 1⟩
  have hone : ‖charValue χ₁ D‖ = 1 := by
    simp [χ₁, charValue, MulChar.one_apply <| isUnit_of_subsingleton _]
  have hv := selectedCellMass_nonneg ν block s h j
  rw [hsum, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv,
    Real.norm_of_nonneg <| Finset.sum_nonneg fun _ _ => by positivity]
  refine le_mul_of_one_le_right (inv_nonneg.mpr hv) ?_
  exact le_of_eq_of_le (by rw [hone, one_pow])
    <| Finset.single_le_sum (f := fun χ => ‖charValue χ D‖ ^ 2)
        (fun _ _ => by positivity) <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, DirichletCharacter.isPrimitive_one_level_one⟩

/-- For a comparison pattern of upstream's residual form, each pair of good
cells has `v_j⁻¹ v_{j'}⁻¹` at most the supremum of the coefficient. -/
lemma inv_mul_inv_le_sSup {Q : ℕ}
    (hQ : 0 < Q) {h ξ : ℝ} (hJ : 0 < J)
    (hcoef : ∀ a b u, ν.coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a))
    {j j' : ℤ} (hj : j ∈ goodCells ν block false h ξ) (hj' : j' ∈ goodCells ν block true h ξ) :
    (selectedCellMass ν block false h j)⁻¹ * (selectedCellMass ν block true h j')⁻¹ ≤
      sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
        ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
  obtain ⟨u₁, -, hu₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
  obtain ⟨u₂, -, hu₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj').1
  -- auxiliary labels from `u₁` in block `false` and from `u₂` in block `true`
  let u := fun g => if block g = false then u₁ g else u₂ g
  have hp₁ : selectedProduct ν block false u = selectedProduct ν block false u₁ := by
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : block g = false <;> simp [u, hb]
  have hp₂ : selectedProduct ν block true u = selectedProduct ν block true u₂ := by
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : block g = false <;> simp [u, hb]
  -- labels repeating `u` in the first `J` slots
  let e : G.BigLabels <| J + 1 := fun g k =>
    if hk : k.val < J then u g ⟨k.val, hk⟩ else u g ⟨0, hJ⟩
  have he : ∀ s, selectedEndpoint ν block s e = selectedProduct ν block s u := by
    intro s
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    simp [e, Pattern.slot]
  have hval : ‖ν.coefficient e e u‖ ≥
      (selectedCellMass ν block false h j)⁻¹ * (selectedCellMass ν block true h j')⁻¹ := by
    rw [hcoef, he, he, hp₁, hp₂, norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    exact mul_le_mul (inv_le_norm_selectedKernel ν block false hQ hj hu₁)
      (inv_le_norm_selectedKernel ν block true hQ hj' hu₂)
      (inv_nonneg.mpr <| selectedCellMass_nonneg ν block true h j') <| norm_nonneg _
  exact hval.trans <| le_csSup (Set.finite_range _).bddAbove ⟨(e, e, u), rfl⟩

end

/-!
# Comparison patterns as sums of product terms

A comparison pattern of upstream's residual family has coefficient
`-(-1)^{Σ|C|} K_false(D_A, X_A) K_true(D_B, X_B)`. Expanding both kernels over
good cells and characters (`selectedKernel_eq_sum`) writes it as a sum over
`terms` of `β φ(D_A) φ'(D_B) ψ(X_A) ψ'(X_B)` (`termKernel`), with
`|β| = v_j⁻¹ v_{j'}⁻¹`. As `patternPairing` is linear in its kernel
(`patternPairing_sum`), the pattern's pairing is the sum of the term pairings
(`rawPairing_comparison`). Each term weight is at most the pattern's
supremum (`inv_mul_inv_le_sSup`), and there are at most `ξ⁻² Q⁴` terms, so the
term weights of a comparison pattern sum to at most `ξ⁻² Q⁴` times its
supremum (`sum_norm_termWeight_le`).
-/

/-! ### Linearity of `patternPairing` -/

section
open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G : PrimeGroups} {J m : ℕ}

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (q₀ : ℝ)

/-- `patternPairing` is additive in its kernel. -/
lemma patternPairing_add {J : ℕ} (C : ι → Finset (Fin J))
    (K K' : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C (fun p p' a => K p p' a + K' p p' a) ζ S f g =
      patternPairing P q₀ C K ζ S f g + patternPairing P q₀ C K' ζ S f g := by
  simp only [patternPairing, mul_add, add_mul, Finset.sum_add_distrib]

/-- `patternPairing` vanishes for the zero kernel. -/
lemma patternPairing_zero {J : ℕ} (C : ι → Finset (Fin J)) (ζ : ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C (fun _ _ _ => 0) ζ S f g = 0 := by
  simp [patternPairing]

/-- `patternPairing` is linear in its kernel. -/
lemma patternPairing_sum {J : ℕ} (C : ι → Finset (Fin J)) {α : Type*} (T : Finset α)
    (K : α → (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C (fun p p' a => ∑ τ ∈ T, K τ p p' a) ζ S f g =
      ∑ τ ∈ T, patternPairing P q₀ C (K τ) ζ S f g := by
  induction T using Finset.induction_on with
  | empty => exact patternPairing_zero P q₀ C ζ S f g
  | insert τ T hτ ih =>
    simp_rw [Finset.sum_insert hτ]
    rw [patternPairing_add, ih]

end

/-! ### The terms of a comparison pattern -/

section
variable (ν : Pattern G J 1 m) (block : G.BigGroup → Bool)

/-- The terms of a comparison pattern: a good cell and a character for each
block. -/
noncomputable def terms (Q : ℕ)
    (h ξ : ℝ) : Finset (ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) :=
  goodCells ν block false h ξ ×ˢ primitiveCharacters Q ×ˢ goodCells ν block true h ξ ×ˢ
    primitiveCharacters Q

variable {Q : ℕ} (h : ℝ) (τ : ℤ × CharacterIndex Q × ℤ × CharacterIndex Q)

/-- The weight `β = -(-1)^{Σ|C|} v_j⁻¹ v_{j'}⁻¹` of a term. -/
noncomputable def termWeight : ℂ :=
  -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
    (((selectedCellMass ν block false h τ.1)⁻¹ : ℝ) *
      ((selectedCellMass ν block true h τ.2.2.1)⁻¹ : ℝ) : ℂ)

/-- The kernel `β φ(D_A) φ'(D_B) ψ(X_A) ψ'(X_B)` of a term, with `A, B` the
block slots, `D` the auxiliary labels, `X_A` the target and `X_B` the source
labels. -/
noncomputable def termKernel
    (p p' : Fin G.count → Fin (J + 1) → ℕ) (a : Fin G.count → Fin J → ℕ) : ℂ :=
  termWeight ν block h τ * cellTest h τ.1 τ.2.1 (slotProduct (blockSlots ν block false) a) *
    cellTest h τ.2.2.1 τ.2.2.2 (slotProduct (blockSlots ν block true) a) *
    cellMark h τ.1 τ.2.1 (slotProduct (blockSlots ν block false) fun g i => p' g i.castSucc) *
    cellMark h τ.2.2.1 τ.2.2.2 (slotProduct (blockSlots ν block true) fun g i => p g i.castSucc)

end

/-- The slot product of trimmed upstream auxiliary labels is positive. -/
lemma slotProduct_trim_pos (C A : Fin G.count → Finset (Fin J)) (u : G.Aux J) :
    0 < slotProduct A (trim C u) := by
  refine Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => ?_
  unfold trim
  split_ifs
  · exact G.prime g _ (u g i).property |>.pos
  · exact one_pos

/-- A product of two double sums is a sum over the four-fold product. -/
private lemma sum_mul_sum_four {α β γ δ : Type*} (s : Finset α) (t : Finset β) (s' : Finset γ)
    (t' : Finset δ) (x : α → β → ℂ) (y : γ → δ → ℂ) :
    (∑ i ∈ s, ∑ k ∈ t, x i k) * (∑ i' ∈ s', ∑ k' ∈ t', y i' k') =
      ∑ τ ∈ s ×ˢ t ×ˢ s' ×ˢ t', x τ.1 τ.2.1 * y τ.2.2.1 τ.2.2.2 := by
  simp_rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

variable {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}

/-- The pairing of a comparison pattern of upstream's residual form is the sum
of its term pairings. -/
theorem rawPairing_comparison (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (ζ : ℝ) (v : Fin B.count) (block : G.BigGroup → Bool) (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ)
    (hcoef : ∀ a b u, (B.pattern v).coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, (B.pattern v |>.changed g).card)) *
        selectedKernel (B.pattern v) block false Q h ξ
          (selectedProduct (B.pattern v) block false u)
          (selectedEndpoint (B.pattern v) block false b) *
        selectedKernel (B.pattern v) block true Q h ξ
          (selectedProduct (B.pattern v) block true u)
          (selectedEndpoint (B.pattern v) block true a))
    (hV : ∀ g, G.V g ≠ 0) (S S' : Finset ℕ) (f g : ℕ → ℂ) (hg : ∀ n ∉ S', g n = 0) :
    rawPairing (B.model 1 ζ) v S S' f g =
      ∑ τ ∈ terms (B.pattern v) block Q h ξ,
        patternPairing G.primes q₀ (B.pattern v).changed (termKernel (B.pattern v) block h τ)
          ζ S f g := by
  rw [← patternPairing_sum]
  refine rawPairing_eq B ζ v _ (fun a b u => ?_) hV S S' f g hg
  rw [hcoef, selectedProduct_eq, selectedProduct_eq, selectedEndpoint_eq, selectedEndpoint_eq,
    selectedKernel_eq_sum _ _ _ _ hξ <| slotProduct_trim_pos _ _ u,
    selectedKernel_eq_sum _ _ _ _ hξ <| slotProduct_trim_pos _ _ u, mul_assoc,
    sum_mul_sum_four, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [termKernel, termWeight]
  push_cast
  ring

/-! ### The term weights -/

variable (ν : Pattern G J 1 m)

/-- The supremum of a pattern's coefficient is nonnegative. -/
lemma sSup_norm_nonneg :
    0 ≤ sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
      ‖ν.coefficient z.1 z.2.1 z.2.2‖) :=
  Real.sSup_nonneg fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _

/-- The term weights of a comparison pattern sum to at most `ξ⁻² Q⁴` times its
supremum. -/
lemma sum_norm_termWeight_le (block : G.BigGroup → Bool) {Q : ℕ}
    {h ξ : ℝ} (hξ : 0 < ξ) (hV : ∀ g, G.V g ≠ 0) (hJ : 0 < J)
    (hcoef : ∀ a b u, ν.coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a)) :
    ∑ τ ∈ terms ν block Q h ξ, ‖termWeight ν block h τ‖ ≤
      ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 *
        sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
          ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
  -- each term weight is at most the supremum
  have hterm : ∀ τ ∈ terms ν block Q h ξ, ‖termWeight ν block h τ‖ ≤
      sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
        ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
    intro τ hτ
    simp only [terms, Finset.mem_product] at hτ
    have hQ : 0 < Q := Fin.pos τ.2.1.1
    rw [termWeight, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg <| inv_nonneg.mpr <| selectedCellMass_nonneg _ _ _ _ _,
      Real.norm_of_nonneg <| inv_nonneg.mpr <| selectedCellMass_nonneg _ _ _ _ _]
    exact inv_mul_inv_le_sSup ν block hQ hJ hcoef hτ.1 hτ.2.2.1
  refine Finset.sum_le_sum hterm |>.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ <| sSup_norm_nonneg ν
  have hg₁ := card_goodCells_le ν block false (h := h) hξ hV
  have hg₂ := card_goodCells_le ν block true (h := h) hξ hV
  have hχ : (primitiveCharacters Q |>.card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    exact_mod_cast card_primitiveCharacters_le Q
  simp only [terms, Finset.card_product]
  push_cast
  calc _
      ≤ ξ⁻¹ * ((Q : ℝ) ^ 2 * (ξ⁻¹ * (Q : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

end

/-!
# The expanded family

From an upstream family in residual form, with raw pattern `raw` and blocks
`block`, the comparison patterns of `GraphTransference` are the terms of its
other patterns (`famIndex`, enumerated by `famPoint`). Upstream's pairing of
endpoints of the position alone is the raw pattern pairing plus the term
pairings (`pairing_eq_family`), and the term weights sum to at most
`ξ⁻² Q⁴` times the pattern mass (`sum_norm_termWeight_family_le`).
-/

open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G : PrimeGroups} {J m : ℕ}
  {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}

section
variable (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m) (raw : Fin B.count)
  (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)

/-- The terms of all comparison patterns. -/
noncomputable def famIndex :
    Finset (Σ _ : Fin B.count, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) :=
  Finset.univ.erase raw |>.sigma fun v => terms (B.pattern v) block Q h ξ

/-- The `ν`-th term of the comparison patterns. -/
noncomputable def famPoint (ν : Fin (famIndex B raw block Q h ξ).card) :
    Σ _ : Fin B.count, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q :=
  famIndex B raw block Q h ξ |>.equivFin.symm ν |>.val

/-- Summing over the enumerated terms is summing over the comparison patterns
and their terms. -/
lemma sum_famPoint {R : Type*} [AddCommMonoid R]
    (Φ : (Σ _ : Fin B.count, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) → R) :
    ∑ ν, Φ (famPoint B raw block Q h ξ ν) =
      ∑ v ∈ Finset.univ.erase raw, ∑ τ ∈ terms (B.pattern v) block Q h ξ, Φ ⟨v, τ⟩ := by
  unfold famPoint
  rw [Equiv.sum_comp (famIndex B raw block Q h ξ).equivFin.symm fun σ => Φ σ.val,
    Finset.sum_coe_sort (famIndex B raw block Q h ξ) Φ, famIndex, Finset.sum_sigma]

end

variable (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m) (raw : Fin B.count)
  (block : G.BigGroup → Bool) (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ)
  (hraw : ∀ g, (B.pattern raw).changed g = ∅)
  (hraw' : ∀ a b u, (B.pattern raw).coefficient a b u = 1)
  (hcoef : ∀ v, v ≠ raw → ∀ a b u, (B.pattern v).coefficient a b u =
    -((-1 : ℂ) ^ (∑ g, (B.pattern v |>.changed g).card)) *
      selectedKernel (B.pattern v) block false Q h ξ
        (selectedProduct (B.pattern v) block false u)
        (selectedEndpoint (B.pattern v) block false b) *
      selectedKernel (B.pattern v) block true Q h ξ
        (selectedProduct (B.pattern v) block true u)
        (selectedEndpoint (B.pattern v) block true a))
  (hne : ∀ v, v ≠ raw → ∃ g, B.pattern v |>.changed g |>.Nonempty) (hV : ∀ g, G.V g ≠ 0)
include hξ hcoef hV

include hraw hraw' in
/-- Upstream's pairing of endpoints of the position alone is the raw pattern
pairing plus the pairings of all terms of the comparison patterns. -/
theorem pairing_eq_family (ζ X : ℝ) (S S' : Finset ℕ) (f g : ℕ → ℂ)
    (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) (hg : ∀ n ∉ S', g n = 0) :
    (B.model 1 ζ).pairing X (targets (B.model 1 ζ) S') (extend S f) (g ·.1.toNat) =
      patternPairing G.primes q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) ζ S f g +
        ∑ ν, patternPairing G.primes q₀
          (fun g => blockSlots (B.pattern (famPoint B raw block Q h ξ ν).1) block false g ∪
            blockSlots (B.pattern (famPoint B raw block Q h ξ ν).1) block true g)
          (termKernel (B.pattern (famPoint B raw block Q h ξ ν).1) block h
            (famPoint B raw block Q h ξ ν).2) ζ S f g := by
  rw [pairing_eq_sum _ X S S' f g hS]
  change ∑ v : Fin B.count, rawPairing (B.model 1 ζ) v S S' f g = _
  rw [← Finset.add_sum_erase _ _ <| Finset.mem_univ raw]
  congr 1
  · rw [rawPairing_eq B ζ raw (fun _ _ _ => 1) (fun a b u => hraw' _ _ _) hV S S' f g hg]
    congr 1
    exact funext hraw
  · rw [sum_famPoint B raw block Q h ξ fun σ => patternPairing G.primes q₀
      (fun g => blockSlots (B.pattern σ.1) block false g ∪ blockSlots (B.pattern σ.1) block true g)
      (termKernel (B.pattern σ.1) block h σ.2) ζ S f g]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [rawPairing_comparison B ζ v block Q hξ (hcoef v <| Finset.ne_of_mem_erase hv) hV S S' f g
      hg]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    exact funext fun g => blockSlots_disjoint_union _ block g |>.2.symm

include hne in
/-- The term weights of all comparison patterns sum to at most `ξ⁻² Q⁴` times
the pattern mass. -/
lemma sum_norm_termWeight_family_le :
    ∑ ν, ‖termWeight (B.pattern (famPoint B raw block Q h ξ ν).1) block h
        (famPoint B raw block Q h ξ ν).2‖ ≤
      ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 * (B.model 1 0).patternMass := by
  rw [sum_famPoint B raw block Q h ξ fun σ => ‖termWeight (B.pattern σ.1) block h σ.2‖]
  refine Finset.sum_le_sum (by
    intro v hv
    have hv' := Finset.ne_of_mem_erase hv
    obtain ⟨g, i, -⟩ := hne v hv'
    exact sum_norm_termWeight_le (B.pattern v) block hξ hV (Fin.pos i) <| hcoef v hv') |>.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ <| by positivity
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun v _ _ => sSup_norm_nonneg <| B.pattern v

end Erdos408.Graph
