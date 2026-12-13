module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Finite data for §2 of Weighted dilation graphs. No placeholder proofs. -/

@[expose] public noncomputable section

namespace Erdos821.S2

section
attribute [local instance] Classical.propDecidable

/-- §1 logarithmic scales. -/
def L (x : ℝ) : ℝ := Real.log x

variable {a : ℕ}

section
variable (π : Finset <| Finset <| Fin a)

-- The maximum does not require a nonempty label space when evaluated via `sSup`.
/-- Birth collections are disjoint nonsingleton blocks of potential addresses. -/
def BirthCollection : Prop :=
  (∀ B ∈ π, 2 ≤ B.card) ∧ (π : Set (Finset <| Fin a)).Pairwise Disjoint

/-- Equality rank adds |B|-1 separately for each block. -/
def birthRank : ℕ := ∑ B ∈ π, (B.card - 1)

def birthMobius : ℤ :=
  ∏ B ∈ π, (-1 : ℤ) ^ (B.card - 1) * (Nat.factorial <| B.card - 1 : ℤ)

end

def birthEvent (performed : Finset <| Fin a) (value : Fin a → ℕ)
    (π : Finset <| Finset <| Fin a) : Prop :=
  ∀ B ∈ π, B ⊆ performed ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j

end

/-! Cycle supports as disjoint blocks of birth addresses. -/

section

variable {a : ℕ} (σ : Equiv.Perm <| Fin a)

def cycleBirthBlocks : Finset <| Finset <| Fin a :=
  σ.cycleFactorsFinset.image Equiv.Perm.support

theorem cycleBirthBlocks_collection :
    BirthCollection <| cycleBirthBlocks σ := by
  classical
  constructor
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc |>.1.two_le_card_support
  · intro B hB C hC hBC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hC
    exact σ.cycleFactorsFinset_pairwise_disjoint hc hd (fun h => hBC <| congrArg Equiv.Perm.support h) |>.disjoint_support

theorem cycleBirthBlocks_union :
    (cycleBirthBlocks σ).biUnion id = σ.support := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mpr ⟨c, hc, hi⟩
  · intro hi
    obtain ⟨c, hc, hi⟩ := (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mp hi
    exact Finset.mem_biUnion.mpr ⟨c.support, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hi⟩

/-- A block event records exactly the supported, value-preserving cycles. -/
theorem cycleBirthBlocks_event
    (performed : Finset <| Fin a) (value : Fin a → ℕ) :
    birthEvent performed value (cycleBirthBlocks σ) ↔
      σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨c, hc, hi⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
      exact h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩) |>.1 hi
    · intro i
      by_cases hi : σ i = i
      · rw [hi]
      · obtain ⟨c, hc, hic⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
            <| Equiv.Perm.mem_support.mpr hi
        rw [← Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc |>.2 i hic]
        exact h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩) |>.2
          (c i) (Equiv.Perm.apply_mem_support.mpr hic) i hic
  · rintro ⟨hs, hv⟩ B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    constructor
    · exact Equiv.Perm.mem_cycleFactorsFinset_support_le hc |>.trans hs
    · intro i hi j hj
      have hp : ∀ n : ℕ, ∀ x, value ((c ^ n) x) = value x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          intro x
          rw [pow_succ, Equiv.Perm.mul_apply, ih, show ∀ x, value (c x) = value x by
            intro x
            by_cases hx : x ∈ c.support
            · rw [Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc |>.2 x hx]
              exact hv x
            · rw [Equiv.Perm.notMem_support.mp hx]]
      obtain ⟨n, hn⟩ :=
        Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc |>.1.sameCycle
          (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj) |>.exists_nat_pow_eq
      rw [← hn]
      exact hp n i |>.symm

end

/-! Distinctness on performed addresses as a signed permutation sum. -/

section
attribute [local instance] Classical.propDecidable

/-- A permutation supported on performed addresses and preserving their values
has total sign sum one precisely when those values are distinct. -/
theorem performed_value_preserving_sign_sum {α : Type*} [Fintype α] [DecidableEq α]
    (performed : Finset α) (value : α → ℕ) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ σ : Equiv.Perm α,
        if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
          then (Equiv.Perm.sign σ : ℤ) else 0 := by
  classical
  let M : Matrix α α ℤ := fun r c =>
    if c ∈ performed then (if r ∈ performed ∧ value r = value c then 1 else 0)
    else if r = c then 1 else 0
  have hdet : (if Set.InjOn value performed then (1 : ℤ) else 0) = M.det := by
    by_cases hv : Set.InjOn value performed
    · have hM : M = 1 := by
        ext r c
        by_cases hc : c ∈ performed
        · have he : r ∈ performed ∧ value r = value c ↔ r = c := by
            constructor
            · rintro ⟨hr, he⟩
              exact hv hr hc he
            · grind
          simp only [M, ite_eq_left hc, he, Matrix.one_apply]
        · simp only [M, ite_eq_right hc, Matrix.one_apply]
      simp [hv, hM]
    · change ¬ (∀ r ∈ performed, ∀ c ∈ performed, value r = value c → r = c) at hv
      push Not at hv
      obtain ⟨r, hr, c, hc, he, hrc⟩ := hv
      have hrows : M r = M c := by
        funext k
        by_cases hk : k ∈ performed
        · simp [M, hk, hr, hc, he]
        · grind
      simp only [show ¬ Set.InjOn value performed from fun h => hrc <| h hr hc he, ↓reduceIte]
      exact Matrix.det_zero_of_row_eq hrc hrows |>.symm
  let cond (σ : Equiv.Perm α) (i : α) : Prop :=
    if i ∈ performed then σ i ∈ performed ∧ value (σ i) = value i else σ i = i
  have hcond (σ : Equiv.Perm α) : (∀ i, cond σ i) ↔
      σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
    constructor
    · intro h
      constructor
      · intro i hi
        by_contra hn
        exact Equiv.Perm.mem_support.mp hi <| by simpa only [cond, ite_eq_right hn] using h i
      grind
    · rintro ⟨hs, hv⟩ i
      by_cases hi : i ∈ performed
      · have ho : σ i ∈ performed := by
          by_cases hfix : σ i = i
          · simpa only [hfix] using hi
          · exact hs <| Equiv.Perm.apply_mem_support.mpr <| Equiv.Perm.mem_support.mpr hfix
        grind
      · simpa only [cond, ite_eq_right hi] using (Equiv.Perm.notMem_support.mp fun h => hi <| hs h)
  have hentry (σ : Equiv.Perm α) (i : α) :
      M (σ i) i = if cond σ i then (1 : ℤ) else 0 := by
    by_cases hi : i ∈ performed <;> simp only [M, cond, hi, ↓reduceIte]
  have hprod (σ : Equiv.Perm α) :
      (∏ i, M (σ i) i) =
        if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i then (1 : ℤ) else 0 := by
    by_cases he : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
    · have hc := hcond σ |>.mpr he
      rw [ite_eq_left he]
      apply Finset.prod_eq_one
      intro i _
      rw [hentry]
      exact ite_eq_left <| hc i
    · obtain ⟨i, hi⟩ := not_forall.mp fun h => he <| hcond σ |>.mp h
      rw [ite_eq_right he]
      apply Finset.prod_eq_zero <| Finset.mem_univ i
      rw [hentry]
      exact ite_eq_right hi

  exact Eq.trans hdet <| by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      rw [hprod]
      split_ifs <;> simp

end

/-! Counting cycles on a prescribed support by fixing their first address. -/

section
attribute [local instance] Classical.propDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

variable (B : Finset α)

def cyclesOn : Finset <| Equiv.Perm α :=
  Finset.univ.filter fun c => c.IsCycle ∧ c.support = B

section
variable (x : α)

def tailOrders : Finset <| List α :=
  B.erase x |>.toList.permutations.toFinset

variable (hx : x ∈ B)
include hx

omit [Fintype α] in
lemma tailOrders_properties (l : List α) (hl : l ∈ tailOrders B x) :
    l.Nodup ∧ x ∉ l ∧ l.toFinset = B.erase x ∧ l.length = B.card - 1 := by
  have hp := List.mem_permutations.mp <| List.mem_toFinset.mp hl
  have hn := hp.nodup_iff.mpr (B.erase x).nodup_toList
  have hs : l.toFinset = B.erase x := by
    ext y
    simpa only [List.mem_toFinset, Finset.mem_toList] using
      (hp.mem_iff : y ∈ l ↔ y ∈ (B.erase x).toList)
  refine ⟨hn, ?_, hs, ?_⟩
  · intro hxl
    have hxm := List.mem_toFinset.mpr hxl
    rw [hs] at hxm
    exact Finset.notMem_erase x B hxm
  · rw [hp.length_eq, Finset.length_toList, Finset.card_erase_of_mem hx]

variable (hB : 2 ≤ B.card)
include hB

lemma anchoredCycle_properties (l : List α) (hl : l ∈ tailOrders B x) :
    (x :: l).Nodup ∧ 2 ≤ (x :: l).length ∧
      (x :: l).formPerm.IsCycle ∧ (x :: l).formPerm.support = B ∧
      (x :: l).formPerm.toList x = x :: l := by
  obtain ⟨hn, hxl, hs, hlen⟩ := tailOrders_properties B x hx l hl
  have hn' := List.nodup_cons.mpr ⟨hxl, hn⟩
  have hlen' : 2 ≤ (x :: l).length := by simp only [List.length_cons, hlen]; omega
  have hs' : (x :: l).toFinset = B := by
    simp only [List.toFinset_cons, hs, Finset.insert_erase hx]
  refine ⟨hn', hlen', List.isCycle_formPerm hn' hlen', ?_, ?_⟩
  · rw [List.support_formPerm_of_nodup _ hn', hs']
    intro y hy
    simp_all
  · simpa using Equiv.Perm.toList_formPerm_nontrivial (x :: l) hlen' hn'

lemma anchoredCycle_image :
    (tailOrders B x).image (fun l => (x :: l).formPerm) = cyclesOn B := by
  ext c
  constructor
  · intro hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    have hp := anchoredCycle_properties B x hx hB l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1, hp.2.2.2.1⟩
  · intro hc
    obtain ⟨_, hcyc, hs⟩ := Finset.mem_filter.mp hc
    have hx' : x ∈ c.support := by simpa only [hs] using hx
    have hlist : (c.toList x).toFinset = B := by
      rw [← hs]
      ext y
      simp only [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
      constructor
      · rintro ⟨hxy, _⟩
        exact hxy.mem_support_iff.mp hx'
      · intro hy
        exact ⟨hcyc.sameCycle (Equiv.Perm.mem_support.mp hx')
          <| Equiv.Perm.mem_support.mp hy, hx'⟩
    cases heq : c.toList x with
    | nil =>
      exact False.elim <| Equiv.Perm.toList_eq_nil_iff.mp heq hx'
    | cons y l =>
      have hy : y = x := by
        simpa only [heq, List.getElem_cons_zero] using c.toList_getElem_zero x hx'
      subst y
      have hnodup : (x :: l).Nodup := by simpa only [heq] using c.nodup_toList x
      have hn := List.nodup_cons.mp hnodup |>.2
      have hxl := List.nodup_cons.mp hnodup |>.1
      have htail : l.toFinset = B.erase x := by
        rw [← show insert x l.toFinset = B by
          simpa only [heq, List.toFinset_cons] using hlist]
        simp only [Finset.erase_insert_eq_erase]
        exact Finset.erase_eq_of_notMem (by simpa using hxl) |>.symm
      have hl : l ∈ tailOrders B x := by
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply List.perm_of_nodup_nodup_toFinset_eq hn (B.erase x).nodup_toList
        simpa only [Finset.toList_toFinset] using htail
      exact Finset.mem_image.mpr ⟨l, hl, by
        rw [← heq, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq <| Equiv.Perm.mem_support.mp hx']⟩

lemma anchoredCycle_injective :
    Set.InjOn (fun l : List α => (x :: l).formPerm) <| tailOrders B x := by
  intro l hl l' hl' h
  have h1 := anchoredCycle_properties B x hx hB l hl |>.2.2.2.2
  have h2 := anchoredCycle_properties B x hx hB l' hl' |>.2.2.2.2
  grind

end

/-- There are (|B|-1)! cycles with prescribed support B. -/
theorem cyclesOn_card (hB : 2 ≤ B.card) :
    (cyclesOn B).card = (B.card - 1).factorial := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  rw [← anchoredCycle_image B x hx hB,
    Finset.card_image_of_injOn <| anchoredCycle_injective B x hx hB]
  unfold tailOrders
  rw [List.toFinset_card_of_nodup <| List.nodup_permutations _ (B.erase x).nodup_toList,
    List.length_permutations, Finset.length_toList, Finset.card_erase_of_mem hx]

end

/-! Equality rank and the signs of cycle decompositions. -/

section

variable {a : ℕ}

/-- Rank plus the number of nonsingleton blocks is the number of addresses used. -/
theorem birthRank_add_card (π : Finset <| Finset <| Fin a)
    (hπ : BirthCollection π) :
    birthRank π + π.card = (π.biUnion id).card := by
  classical
  have he : (∑ B ∈ π, B.card) = birthRank π + π.card := by
    calc
      _ = ∑ B ∈ π, (B.card - 1 + 1) := by
        apply Finset.sum_congr rfl
        intro B hB
        have := hπ.1 B hB
        omega
      _ = _ := by
        simp [birthRank, Finset.sum_add_distrib]
  exact he.symm.trans (Finset.card_biUnion hπ.2).symm

variable (σ : Equiv.Perm <| Fin a)

theorem cycleFactors_support_injective :
    Set.InjOn (fun c : Equiv.Perm <| Fin a => c.support)
      (σ.cycleFactorsFinset : Set (Equiv.Perm <| Fin a)) := by
  classical
  intro c hc d hd hsd
  by_contra hcd
  have hdis := σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd |>.disjoint_support
  simp_all

theorem cycleBirthBlocks_card :
    (cycleBirthBlocks σ).card = σ.cycleFactorsFinset.card := by
  classical
  exact Finset.card_image_of_injOn <| cycleFactors_support_injective σ

theorem cycleBirthBlocks_rank_add_card :
    birthRank (cycleBirthBlocks σ) + σ.cycleFactorsFinset.card = σ.support.card := by
  simpa only [cycleBirthBlocks_card, cycleBirthBlocks_union] using
    birthRank_add_card (cycleBirthBlocks σ) <| cycleBirthBlocks_collection σ

/-- The sign of a permutation is (-1) to its equality rank. -/
theorem cycleBirthBlocks_sign :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank (cycleBirthBlocks σ) := by
  classical
  have hs : (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (σ.support.card + σ.cycleFactorsFinset.card) := by
    have hp := congrArg (fun u : ℤˣ => (u : ℤ)) <| Equiv.Perm.sign_of_cycleType σ
    rw [Equiv.Perm.sum_cycleType] at hp
    simpa [Equiv.Perm.cycleType] using hp
  rw [hs, show σ.support.card + σ.cycleFactorsFinset.card =
      birthRank (cycleBirthBlocks σ) + 2 * σ.cycleFactorsFinset.card by
    have := cycleBirthBlocks_rank_add_card σ
    omega, pow_add, pow_mul]
  simp

end

/-! The factorial fibers of the cycle-support map. -/

section
attribute [local instance] Classical.propDecidable

variable {a : ℕ}

abbrev CycleChoices (π : Finset <| Finset <| Fin a) :=
  (B : π) → {c : Equiv.Perm (Fin a) // c ∈ cyclesOn B.val}

section
variable {π : Finset <| Finset <| Fin a}

lemma cycleChoice_spec
    (τ : CycleChoices π) (B : π) : (τ B).val.IsCycle ∧ (τ B).val.support = B.val :=
  Finset.mem_filter.mp (τ B).property |>.2

def cycleSelection (τ : CycleChoices π) :
    Finset <| Equiv.Perm <| Fin a := Finset.univ.image fun B : π => τ B |>.val

variable (hπ : BirthCollection π)
include hπ

section
variable (τ : CycleChoices π)

lemma cycleSelection_disjoint :
    (cycleSelection τ : Set (Equiv.Perm <| Fin a)).Pairwise Equiv.Perm.Disjoint := by
  intro c hc d hd hcd
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hd
  have hBC : B.val ≠ C.val := fun h => hcd <| congrArg (fun B => τ B |>.val) <| Subtype.ext h
  apply Equiv.Perm.disjoint_iff_disjoint_support.mpr
  rw [cycleChoice_spec τ B |>.2, cycleChoice_spec τ C |>.2]
  exact hπ.2 B.property C.property hBC

def cycleProduct : Equiv.Perm <| Fin a :=
  cycleSelection τ |>.noncommProd id <| cycleSelection_disjoint hπ τ |>.mono' fun _ _ h => h.commute

lemma cycleProduct_factors :
    (cycleProduct hπ τ).cycleFactorsFinset = cycleSelection τ := by
  apply Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
  constructor
  · intro c hc
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
    exact cycleChoice_spec τ B |>.1
  · exact ⟨cycleSelection_disjoint hπ τ, rfl⟩

lemma cycleProduct_blocks :
    cycleBirthBlocks (cycleProduct hπ τ) = π := by
  unfold cycleBirthBlocks
  rw [cycleProduct_factors]
  ext B
  constructor
  · intro hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc
    simpa only [cycleChoice_spec τ C |>.2] using C.property
  · intro hB
    let C : π := ⟨B, hB⟩
    exact Finset.mem_image.mpr ⟨τ C |>.val,
      Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, cycleChoice_spec τ C |>.2⟩

end

lemma cycleProduct_injective : Function.Injective <| cycleProduct hπ := by
  intro τ τ' h
  have hsets : cycleSelection τ = cycleSelection τ' := by
    rw [← cycleProduct_factors hπ τ, ← cycleProduct_factors hπ τ', h]
  funext B
  apply Subtype.ext
  have hc : (τ B).val ∈ cycleSelection τ' := by
    rw [← hsets]
    exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩
  obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hc
  have hCB : C = B := by
    apply Subtype.ext
    have hs := congrArg Equiv.Perm.support hC
    simpa only [cycleChoice_spec τ' C |>.2, cycleChoice_spec τ B |>.2] using hs
  subst C
  exact hC.symm

lemma exists_cycleChoices (σ : Equiv.Perm <| Fin a)
    (hσ : cycleBirthBlocks σ = π) : ∃ τ : CycleChoices π, cycleProduct hπ τ = σ := by
  have hex : ∀ B : π, ∃ c : Equiv.Perm (Fin a),
      c ∈ σ.cycleFactorsFinset ∧ c.support = B.val := by
    intro B
    have hB : B.val ∈ cycleBirthBlocks σ := by rw [hσ]; exact B.property
    exact Finset.mem_image.mp hB
  choose c hc hs using hex
  let τ : CycleChoices π := fun B => ⟨c B, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hc B) |>.1, hs B⟩⟩
  have hsel : cycleSelection τ = σ.cycleFactorsFinset := by
    ext d
    constructor
    · intro hd
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hd
      exact hc B
    · intro hd
      let B : π := ⟨d.support, by rw [← hσ]; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, (cycleFactors_support_injective σ (hc B) hd <| hs B)⟩
  refine ⟨τ, ?_⟩
  apply Equiv.Perm.cycleFactorsFinset_injective
  exact cycleProduct_factors hπ τ |>.trans hsel

end

variable (π : Finset <| Finset <| Fin a)

def permutationsWithBlocks :
    Finset <| Equiv.Perm <| Fin a := Finset.univ.filter fun σ => cycleBirthBlocks σ = π

/-- The fiber over a block collection has exactly the product of cycle factorials. -/
theorem permutationsWithBlocks_card (hπ : BirthCollection π) :
    (permutationsWithBlocks π).card = ∏ B ∈ π, (B.card - 1).factorial := by
  have himage : Finset.univ.image (cycleProduct hπ) = permutationsWithBlocks π := by
    ext σ
    constructor
    · intro h
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycleProduct_blocks hπ τ⟩
    · intro h
      obtain ⟨_, hσ⟩ := Finset.mem_filter.mp h
      obtain ⟨τ, rfl⟩ := exists_cycleChoices hπ σ hσ
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩
  rw [← himage, Finset.card_image_of_injOn (cycleProduct_injective hπ).injOn, Finset.card_univ]
  calc
    _ = ∏ B : π, (cyclesOn B.val).card := by
      simp only [CycleChoices, Fintype.card_pi, Fintype.card_coe]
    _ = ∏ B : π, (B.val.card - 1).factorial := by
      apply Finset.prod_congr rfl
      intro B _
      exact cyclesOn_card B.val <| hπ.1 B.val B.property
  exact Finset.prod_coe_sort π fun B => (B.card - 1).factorial

end

/-! A rank-r permutation is encoded by r pairs of transposed addresses. -/

section
attribute [local instance] Classical.propDecidable

lemma adjacent_swaps_product {α : Type*} [DecidableEq α] (l : List α) :
    ((l.zip l.tail).map fun p => Equiv.swap p.1 p.2).prod = l.formPerm := by
  have hz (l₁ l₂ : List α) :
      ((l₁.zip l₂).map fun p => Equiv.swap p.1 p.2) = List.zipWith Equiv.swap l₁ l₂ := by
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons x xs ih =>
      cases l₂ with
      | nil => simp
      | cons y ys => simp [ih]
  exact congrArg List.prod <| hz l l.tail

lemma adjacent_pairs_length {α : Type*} (l : List α) :
    (l.zip l.tail).length = l.length - 1 := by
  simp

section
variable {a : ℕ}

lemma cycleRank_sum (σ : Equiv.Perm <| Fin a) :
    birthRank (cycleBirthBlocks σ) =
      ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1) := by
  unfold birthRank cycleBirthBlocks
  rw [Finset.sum_image <| cycleFactors_support_injective σ]

lemma cycleRank_mul_disjoint {σ τ : Equiv.Perm <| Fin a}
    (h : σ.Disjoint τ) :
    birthRank (cycleBirthBlocks <| σ * τ) =
      birthRank (cycleBirthBlocks σ) + birthRank (cycleBirthBlocks τ) := by
  rw [cycleRank_sum, h.cycleFactorsFinset_mul_eq_union,
    Finset.sum_union h.disjoint_cycleFactorsFinset, ← cycleRank_sum, ← cycleRank_sum]

/-- A cycle contributes one swap pair for every address except its anchor. -/
theorem exists_rank_swap_pairs (σ : Equiv.Perm <| Fin a) :
    ∃ l : List (Fin a × Fin a),
      l.length = birthRank (cycleBirthBlocks σ) ∧
      (l.map fun p => Equiv.swap p.1 p.2).prod = σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    simp [birthRank, cycleBirthBlocks]
  | base_cycles σ hσ =>
    have hcy := hσ
    obtain ⟨x, hx, _⟩ := hσ
    refine ⟨σ.toList x |>.zip (σ.toList x).tail, ?_, ?_⟩
    · rw [adjacent_pairs_length, Equiv.Perm.length_toList, hcy.cycleOf_eq hx]
      simp [birthRank, cycleBirthBlocks, hcy.cycleFactorsFinset_eq_singleton]
    · rw [adjacent_swaps_product, Equiv.Perm.formPerm_toList, hcy.cycleOf_eq hx]
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    obtain ⟨l, hl, hp⟩ := ihσ
    obtain ⟨l', hl', hp'⟩ := ihτ
    refine ⟨l ++ l', ?_, ?_⟩
    · simp only [List.length_append, hl, hl', cycleRank_mul_disjoint hd]
    · simp [*]

end

def rankPermutations (a r : ℕ) : Finset <| Equiv.Perm <| Fin a :=
  Finset.univ.filter fun σ => birthRank (cycleBirthBlocks σ) = r

section
variable {a r : ℕ}

section
variable (σ : rankPermutations a r)

def rankSwapList : List (Fin a × Fin a) :=
  Classical.choose <| exists_rank_swap_pairs σ.val

lemma rankSwapList_properties :
    (rankSwapList σ).length = r ∧
      (rankSwapList σ |>.map fun p => Equiv.swap p.1 p.2).prod = σ.val := by
  have hp := Classical.choose_spec <| exists_rank_swap_pairs σ.val
  exact ⟨hp.1.trans (Finset.mem_filter.mp σ.property).2, hp.2⟩

def swapPairCode : Fin r → Fin a × Fin a :=
  fun i => rankSwapList σ |>.get ⟨i.val, by rw [rankSwapList_properties σ |>.1]; exact i.isLt⟩

end

theorem swapPairCode_injective :
    Function.Injective <| @swapPairCode a r := by
  intro σ τ h
  have hl : rankSwapList σ = rankSwapList τ := by
    apply List.ext_getElem
    · rw [rankSwapList_properties σ |>.1, rankSwapList_properties τ |>.1]
    · intro i hi hi'
      have he := congrArg (· ⟨i, by rw [← rankSwapList_properties σ |>.1]; exact hi⟩) h
      exact he
  apply Subtype.ext
  exact Eq.trans (rankSwapList_properties σ).2.symm <| Eq.trans (by rw [hl]) (rankSwapList_properties τ).2

end

/-- At most a^(2r) permutations have equality rank r. -/
theorem rankPermutations_card_le (a r : ℕ) :
    (rankPermutations a r).card ≤ a ^ (2 * r) := by
  calc
    _ = _ := Fintype.card_coe _ |>.symm
    _ ≤ a ^ (2 * r) :=
      le_of_le_of_eq (Fintype.card_le_of_injective _ swapPairCode_injective) <| by
      rw [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul]

end

/-! The exact distinct-birth inclusion-exclusion expansion by equality rank. -/

section
attribute [local instance] Classical.propDecidable

section
variable {a : ℕ} (π : Finset <| Finset <| Fin a)

lemma birthMobius_eq_sign_mul_factorials :
    birthMobius π = (-1 : ℤ) ^ birthRank π *
      ∏ B ∈ π, ((B.card - 1).factorial : ℤ) := by
  simp only [birthMobius, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, birthRank]

lemma permutationsWithBlocks_sign_sum (hπ : BirthCollection π) :
    (∑ σ ∈ permutationsWithBlocks π, (Equiv.Perm.sign σ : ℤ)) = birthMobius π := by
  have hs (σ : Equiv.Perm <| Fin a) (hσ : σ ∈ permutationsWithBlocks π) :
      (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank π := by
    rw [cycleBirthBlocks_sign, Finset.mem_filter.mp hσ |>.2]
  calc
    _ = (permutationsWithBlocks π).card * (-1 : ℤ) ^ birthRank π := Eq.trans (Finset.sum_congr rfl hs) <| by simp
    _ = _ := by
      rw [permutationsWithBlocks_card π hπ, birthMobius_eq_sign_mul_factorials]
      simp only [Nat.cast_prod]
      exact mul_comm _ _

end

/-- Distinctness is an exact sum over disjoint nonsingleton blocks.
Unperformed addresses contribute no block conditions. -/
theorem distinct_birth_expansion (a : ℕ) (performed : Finset <| Fin a) (value : Fin a → ℕ) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent performed value π then birthMobius π else 0 := by
  let C : Finset <| Finset <| Finset <| Fin a :=
    Finset.univ.powerset.powerset.filter BirthCollection
  let term (σ : Equiv.Perm <| Fin a) : ℤ :=
    if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      then (Equiv.Perm.sign σ : ℤ) else 0
  have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm <| Fin a)), cycleBirthBlocks σ ∈ C := by
    intro σ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ⟩
    intro B _
    exact Finset.mem_powerset.mpr <| Finset.subset_univ _
  have hterm (π : Finset <| Finset <| Fin a) (σ : Equiv.Perm <| Fin a)
      (hσ : σ ∈ permutationsWithBlocks π) :
      term σ = if birthEvent performed value π then (Equiv.Perm.sign σ : ℤ) else 0 := by
    have he := cycleBirthBlocks_event σ performed value
    rw [Finset.mem_filter.mp hσ |>.2] at he
    simp only [term, ← he]
  have hfiber (π : Finset <| Finset <| Fin a) (hπ : π ∈ C) :
      (∑ σ ∈ Finset.univ.filter (cycleBirthBlocks · = π), term σ) =
        if birthEvent performed value π then birthMobius π else 0 := by
    change (∑ σ ∈ permutationsWithBlocks π, term σ) = _
    exact Eq.trans (Finset.sum_congr rfl <| hterm π) (by
        by_cases he : birthEvent performed value π
        · simp only [ite_eq_left he]
          exact permutationsWithBlocks_sign_sum π (Finset.mem_filter.mp hπ).2
        · simp only [ite_eq_right he, Finset.sum_const_zero])
  calc
    _ = _ := by
      refine performed_value_preserving_sign_sum performed value |>.trans ?_
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      · simp only [term, ite_eq_left h]
      · simp only [term, ite_eq_right h]
    _ = _ := Eq.trans (Finset.sum_fiberwise_of_maps_to hmap term).symm <| Finset.sum_congr rfl hfiber

end

/-! The total absolute Möbius coefficient at equality rank r. -/

attribute [local instance] Classical.propDecidable

lemma birthMobius_natAbs_eq_card {a : ℕ} (π : Finset <| Finset <| Fin a)
    (hπ : BirthCollection π) : (birthMobius π).natAbs = (permutationsWithBlocks π).card := by
  rw [birthMobius_eq_sign_mul_factorials, ← Nat.cast_prod]
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]
  exact permutationsWithBlocks_card π hπ |>.symm

/-- Absolute rank-r coefficients count rank-r permutations. -/
theorem rank_coefficient_eq_card (a r : ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      fun π : Finset <| Finset <| Fin a => BirthCollection π ∧ birthRank π = r,
        (birthMobius π).natAbs) = (rankPermutations a r).card := by
  let C : Finset <| Finset <| Finset <| Fin a := Finset.univ.powerset.powerset.filter
    fun π => BirthCollection π ∧ birthRank π = r
  have hmap : (rankPermutations a r : Set (Equiv.Perm <| Fin a)).MapsTo cycleBirthBlocks C := by
    intro σ hσ
    have hr := Finset.mem_filter.mp hσ |>.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ, hr⟩
    intro B _
    exact Finset.mem_powerset.mpr <| Finset.subset_univ _
  have hfiber (π : Finset <| Finset <| Fin a) (hπ : π ∈ C) :
      (rankPermutations a r).filter (cycleBirthBlocks · = π) = permutationsWithBlocks π := by
    have hr : birthRank π = r := Finset.mem_filter.mp hπ |>.2.2
    ext σ
    simp only [rankPermutations, permutationsWithBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · simp
    · grind
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro π hπ
      exact birthMobius_natAbs_eq_card π (Finset.mem_filter.mp hπ).2.1
    _ = _ :=
      Eq.trans (Finset.sum_congr rfl fun π hπ => congrArg Finset.card (hfiber π hπ).symm) (Finset.card_eq_sum_card_fiberwise hmap).symm

/-- eq:rank-coefficient-count, including rank zero and empty address sets. -/
theorem rank_coefficient_count (a r : ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      fun π : Finset <| Finset <| Fin a => BirthCollection π ∧ birthRank π = r,
        (birthMobius π).natAbs) ≤ a ^ (2 * r) := by
  rw [rank_coefficient_eq_card]
  exact rankPermutations_card_le a r

end Erdos821.S2
