module

public import ADR11.FiveLineages

/-! # Identifiability of the species tree -/

@[expose] public section

namespace ADR11

open Finset
variable {L X : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] {σ σ' : SpeciesTree X} {s : L → X} {a b c : L} {A : Finset X}

/-- The indicator of the traces containing `a` and `b` but not `c`. -/
abbrev rt (a b c : L) (P : Finset L) : ℤ := if a ∈ P ∧ b ∈ P ∧ c ∉ P then 1 else 0

theorem rooted (h : σ.unrootedDist s = σ'.unrootedDist s) (hL : 5 ≤ Fintype.card L) (hab : a ≠ b) : T σ s (rt a b c) = T σ' s (rt a b c) := by
  obtain ⟨S, hS, -, hS'⟩ := exists_subsuperset_card_eq (n := 5) (subset_univ {a, b, c}) (card_le_three.trans (by norm_num)) (by rwa [card_univ])
  simp only [insert_subset_iff, singleton_subset_iff] at hS
  let e := S.equivFinOfCardEq hS'
  have h1 (σ : SpeciesTree X) : T σ s (rt a b c) = ∑ P, rt (e ⟨a, hS.1⟩) (e ⟨b, hS.2.1⟩) (e ⟨c, hS.2.2⟩) P * l σ (s ∘ Subtype.val ∘ e.symm) P := by
    rw [← T_l, T_comp]
    simp [rt]
  rw [h1, h1]
  refine sum_congr rfl fun P _ => ?_
  by_cases h2 : e ⟨a, hS.1⟩ ∈ P ∧ e ⟨b, hS.2.1⟩ ∈ P ∧ e ⟨c, hS.2.2⟩ ∉ P
  · rw [five (unrooted_res (Subtype.val_injective.comp e.symm.injective) h) (one_lt_card.2 ⟨_, h2.1, _, h2.2.1, by simpa using hab⟩)
      (Nat.le_of_lt_succ (card_lt_univ_of_notMem h2.2.2))]
  · simp [rt, h2]

/-- `A` is the smallest cluster containing the taxa of the lineages `a` and `b`. -/
def Span (σ : SpeciesTree X) (s : L → X) (a b : L) (A : Finset X) : Prop :=
  A ∈ σ.clusters ∧ s a ∈ A ∧ s b ∈ A ∧ ∀ B ∈ σ.clusters, s a ∈ B → s b ∈ B → A ⊆ B

theorem exists_span (σ : SpeciesTree X) (s : L → X) (a b : L) : ∃ A, Span σ s a b A := by
  obtain ⟨A, hA⟩ := (σ.clusters.filter fun B => s a ∈ B ∧ s b ∈ B).exists_minimal ⟨univ, by simp [σ.univ_mem]⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hA.1
  exact ⟨A, h1, h2, h3, fun B hB h4 h5 => (σ.laminar A h1 B hB).elim id fun h => h.elim (hA.2 (mem_filter.2 ⟨hB, h4, h5⟩))
    fun h => absurd h4 (disjoint_left.1 h h2)⟩

theorem T_span (hA : Span σ s a b A) : T σ s (rt a b c) = 0 ↔ s c ∈ A := by
  rw [T_eq_zero fun P => by unfold rt; positivity]
  simp only [rt, ite_eq_right_iff, one_ne_zero, imp_false, tc, forall_mem_image, mem_erase, mem_filter, mem_univ, true_and]
  refine ⟨fun h => by_contra fun h1 => h ⟨by rintro rfl; simp at h1, hA.1⟩ ⟨hA.2.1, hA.2.2.1, h1⟩, fun h B hB h1 => h1.2.2 (hA.2.2.2 B hB.2 h1.1 h1.2.1 h)⟩

theorem transfer (hs : s.Surjective) (H : ∀ c, T σ s (rt a b c) = T σ' s (rt a b c)) (hA : Span σ s a b A) : Span σ' s a b A := by
  obtain ⟨B, hB⟩ := exists_span σ' s a b
  convert hB
  ext x
  obtain ⟨c, rfl⟩ := hs x
  rw [← T_span hA, ← T_span hB, H]

theorem exists_pair (hs : s.Surjective) (hA : A ∈ σ.clusters) (h : 2 ≤ #A) : ∃ a b, a ≠ b ∧ Span σ s a b A := by
  obtain ⟨x, hx⟩ := σ.nonempty_of_mem A hA
  obtain ⟨C, h1, h2⟩ := exists_child (σ.singleton_mem x) (A := A) ((singleton_subset_iff.2 hx).ssubset_of_ne (by rintro rfl; simp at h))
  obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
  obtain ⟨y, hy, hy'⟩ := exists_of_ssubset h4
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  refine ⟨a, b, by grind, hA, hx, hy, fun B hB h6 h7 => ?_⟩
  have := σ.laminar A hA B hB
  have := σ.laminar C h3 B hB
  have := h5 B hB
  simp only [Finset.ssubset_def, disjoint_left] at *
  grind

theorem len_span (hs : s.Surjective) (hA : Span σ s a b A) (h : A ≠ univ) :
    ∃ c, ∀ τ : SpeciesTree X, τ.clusters = σ.clusters → T τ s (rt a b c) = τ.length A := by
  obtain ⟨D, hD⟩ := (σ.clusters.filter (A ⊂ ·)).exists_minimal ⟨univ, by simp [σ.univ_mem, ssubset_univ_iff, h]⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hD.1
  obtain ⟨x, hx, hx'⟩ := exists_of_ssubset h2
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨c, fun τ hτ => ?_⟩
  rw [T, hτ, sum_eq_single_of_mem A (mem_filter.2 ⟨hA.1, h⟩)]
  · simp [rt, hA.2.1, hA.2.2.1, hx']
  · intro B hB hn
    have := σ.laminar B (mem_filter.1 hB).1 D h1
    have := hA.2.2.2 B (mem_filter.1 hB).1
    have := hD.2 (y := B)
    have := hA.2.1
    simp only [rt, mem_filter, mem_univ, true_and, Finset.ssubset_iff_subset_ne, disjoint_left, Finset.le_eq_subset] at *
    rw [ite_eq_right, Int.cast_zero, mul_zero]
    grind

theorem ident (σ σ' : SpeciesTree X) (hs : s.Surjective) (hL : 5 ≤ Fintype.card L) (h : σ.unrootedDist s = σ'.unrootedDist s) :
    σ.SameRootedMetricTree σ' ∧ ∀ a b, a ≠ b → s a = s b → {s a} ≠ (univ : Finset X) → σ.length {s a} = σ'.length {s a} := by
  have h1 {σ σ' : SpeciesTree X} (h : σ.unrootedDist s = σ'.unrootedDist s) : σ.clusters ⊆ σ'.clusters := fun A hA => by
    by_cases h2 : 2 ≤ #A
    · obtain ⟨a, b, hab, h3⟩ := exists_pair hs hA h2
      exact (transfer hs (fun _ => rooted h hL hab) h3).1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (show #A = 1 by have := (σ.nonempty_of_mem A hA).card_pos; omega)
      exact σ'.singleton_mem x
  have h2 := (h1 h).antisymm (h1 h.symm)
  have h3 {a b : L} {A : Finset X} (hab : a ≠ b) (hA : Span σ s a b A) (h4 : A ≠ univ) : σ.length A = σ'.length A := by
    obtain ⟨c, h5⟩ := len_span hs hA h4
    rw [← h5 σ rfl, ← h5 σ' h2.symm, rooted h hL hab]
  refine ⟨⟨h2, fun A hA h4 h5 => ?_⟩, fun a b hab h4 h5 => h3 hab ⟨σ.singleton_mem _, by simp, by simp [h4], fun B _ h6 _ => by simpa⟩ h5⟩
  obtain ⟨a, b, hab, h6⟩ := exists_pair hs hA h4
  exact h3 hab h6 h5

theorem four_det {s : Fin 4 → X} (h : ∀ i, J σ (s ∘ e4 i) = J σ' (s ∘ e4 i)) : σ.unrootedDist s = σ'.unrootedDist s := by
  funext U
  by_cases hU : ∃ i, Q4 i = U
  · obtain ⟨i, rfl⟩ := hU
    have := quartets σ s i
    simp only [h, ← quartets σ' s i] at this
    linarith
  · have h3 (σ : SpeciesTree X) : σ.unrootedDist s U = 0 := by
      have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ (insert U (univ.image Q4))) fun U _ _ => ud_nonneg σ s U
      rw [sum_insert (by simpa using hU), ud_sum, sum_image (by decide +kernel)] at h4
      have h5 := quartets σ s
      simp only [Fin.sum_univ_three] at h4 h5
      linarith [ud_nonneg σ s U, h5 0, h5 1, h5 2]
    rw [h3, h3]

theorem J_eq (σ : SpeciesTree X) (ι : Fin 4 ≃ X) : J σ ι = σ.unrootedLength {ι 0, ι 1} := by
  have h (P : Finset X) : (pl ι P = {0, 1} ↔ P = {ι 0, ι 1}) ∧ (pl ι P = {2, 3} ↔ P = {ι 0, ι 1}ᶜ) := by
    simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mem_compl]
    rw [← ι.forall_congr_right, ← ι.forall_congr_right]
    simp [Fin.forall_fin_succ]
  simp only [J, T, jj, h, SpeciesTree.unrootedLength, sum_filter]
  exact sum_congr rfl fun B _ => by split_ifs <;> simp_all

theorem length_ne {A : Finset X} : σ.unrootedLength A ≠ 0 ↔ A ∈ unroot σ.clusters := by
  rw [Ne, SpeciesTree.unrootedLength, sum_eq_zero_iff_of_nonneg fun B hB => (σ.length_pos B (mem_filter.1 hB).1 (mem_filter.1 hB).2.1).le]
  simp only [unroot, mem_union, mem_erase, mem_image, mem_filter]
  push Not
  constructor
  · rintro ⟨B, ⟨hB, h1, rfl | rfl⟩, -⟩
    exacts [.inl ⟨h1, hB⟩, .inr ⟨_, ⟨h1, hB⟩, compl_compl _⟩]
  · rintro (⟨h1, h2⟩ | ⟨B, ⟨h1, h2⟩, rfl⟩)
    exacts [⟨A, ⟨h2, h1, .inl rfl⟩, (σ.length_pos A h2 h1).ne'⟩, ⟨B, ⟨h2, h1, .inr (compl_compl _).symm⟩, (σ.length_pos B h2 h1).ne'⟩]

theorem small_unroot (σ : SpeciesTree X) {A : Finset X} (h : ¬ (2 ≤ #A ∧ 2 ≤ #Aᶜ)) : A ∈ unroot σ.clusters ↔ A ≠ ∅ ∧ A ≠ univ := by
  simp only [unroot, mem_union, mem_erase, mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨B, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨(σ.nonempty_of_mem A h2).ne_empty, h1⟩
    · exact ⟨by simpa using h1, by simpa using (σ.nonempty_of_mem B h2).ne_empty⟩
  · rintro ⟨h1, h2⟩
    have h3 := card_pos.2 (nonempty_iff_ne_empty.2 h1)
    have h4 := card_pos.2 (nonempty_iff_ne_empty.2 (show Aᶜ ≠ ∅ by simpa using h2))
    rcases (by omega : #A = 1 ∨ #Aᶜ = 1) with h5 | h5 <;> obtain ⟨x, h5⟩ := card_eq_one.1 h5
    · exact .inl ⟨h2, h5 ▸ σ.singleton_mem x⟩
    · exact .inr ⟨_, ⟨by simpa using h1, h5 ▸ σ.singleton_mem x⟩, compl_compl A⟩

theorem same_iff (hX : Fintype.card X = 4) : σ.SameUnrootedMetricTree σ' ↔ ∀ ι : Fin 4 ≃ X, J σ ι = J σ' ι := by
  have h0 (A : Finset X) (h : 2 ≤ #A) (h' : 2 ≤ #Aᶜ) : ∃ ι : Fin 4 ≃ X, {ι 0, ι 1} = A := by
    have h1 := card_add_card_compl A
    obtain ⟨a, b, hab, h2⟩ := card_eq_two.1 (show #A = 2 by omega)
    obtain ⟨c, d, hcd, h3⟩ := card_eq_two.1 (show #Aᶜ = 2 by omega)
    have h4 (x) : x ∈ A → x ∉ Aᶜ := by simp
    rw [h3, h2] at h4
    simp only [mem_insert, mem_singleton] at h4
    have h5 : (![a, b, c, d]).Injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind
    exact ⟨.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨h5, by simp [hX]⟩), h2.symm⟩
  simp only [J_eq]
  refine ⟨fun ⟨h1, h2⟩ ι => ?_, fun h => ⟨?_, fun A _ h1 h2 => ?_⟩⟩
  · by_cases h3 : ({ι 0, ι 1} : Finset X) ∈ unroot σ.clusters
    · have h4 : #({ι 0, ι 1} : Finset X) = 2 := by simp
      exact h2 _ h3 h4.ge (by rw [card_compl]; omega)
    · rw [not_not.1 (mt length_ne.1 h3), not_not.1 (mt length_ne.1 (h1 ▸ h3))]
  · ext A
    by_cases h1 : 2 ≤ #A ∧ 2 ≤ #Aᶜ
    · obtain ⟨ι, rfl⟩ := h0 A h1.1 h1.2
      rw [← length_ne, ← length_ne, h]
    · rw [small_unroot σ h1, small_unroot σ' h1]
  · obtain ⟨ι, rfl⟩ := h0 A h1 h2
    exact h ι

theorem four_iff (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) : σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' := by
  rw [same_iff hX]
  refine ⟨fun h ι => inner_eq (congrFun (unrooted_res (s := id) ι.injective h) U4), fun h => ?_⟩
  let ι := (Fintype.equivFinOfCardEq hX).symm
  simpa using unrooted_res ι.symm.injective (four_det (s := ι) fun i => h ((e4 i).trans ι))
