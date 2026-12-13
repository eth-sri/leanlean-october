module

public import ADR11.Coalescent.Factorization

@[expose] public section

namespace ADR11.Computation

open Finset

def decC (n c : ℕ) : Finset (Fin n) := univ.filter fun i => c.testBit i
def decF (n : ℕ) (l : List ℕ) : Finset (Finset (Fin n)) := (l.map (decC n)).toFinset
def Valid (n : ℕ) (l : List ℕ) : Prop := ∀ c ∈ l, c < 2 ^ n

instance (n : ℕ) (l : List ℕ) : Decidable (Valid n l) :=
  inferInstanceAs (Decidable (∀ c ∈ l, c < 2 ^ n))

theorem mem_decC {n c : ℕ} {i : Fin n} : i ∈ decC n c ↔ c.testBit i = true := by simp [decC]

private theorem eq_of_testBit_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i : Fin n, a.testBit i = b.testBit i) : a = b :=
  Nat.eq_of_testBit_eq fun i => if hi : i < n then h ⟨i, hi⟩ else by
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]

theorem decC_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    decC n a = decC n b ↔ a = b :=
  ⟨fun h => eq_of_testBit_lt ha hb fun i => by simpa [mem_decC] using congrArg (i ∈ ·) h, (· ▸ rfl)⟩

theorem decC_or (n a b : ℕ) : decC n (a ||| b) = decC n a ∪ decC n b := by ext i; simp [mem_decC]

theorem decC_subset_iff {n a b : ℕ} (ha : a < 2 ^ n) :
    decC n a ⊆ decC n b ↔ a &&& b = a :=
  ⟨fun h => eq_of_testBit_lt (lt_of_le_of_lt Nat.and_le_left ha) ha fun i => by
    rw [Nat.testBit_and]; have hi : i ∈ decC n a → i ∈ decC n b := @h i
    simp only [mem_decC] at hi; cases ha' : a.testBit i <;> simp_all,
   fun h i hi => by simpa [mem_decC, Nat.testBit_and, mem_decC.1 hi] using congrArg (·.testBit i) h⟩

theorem decC_disjoint_iff {n a b : ℕ} (ha : a < 2 ^ n) :
    Disjoint (decC n a) (decC n b) ↔ a &&& b = 0 :=
  ⟨fun h => eq_of_testBit_lt (lt_of_le_of_lt Nat.and_le_left ha) (Nat.two_pow_pos n) fun i => by
    rw [Nat.testBit_and, Nat.zero_testBit]
    have hi : i ∈ decC n a → i ∉ decC n b := fun hx => disjoint_left.1 h hx
    simp only [mem_decC] at hi; cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all,
   fun h => disjoint_left.2 fun i ha' hb' => by
    simpa [Nat.testBit_and, mem_decC.1 ha', mem_decC.1 hb'] using congrArg (·.testBit i) h⟩

theorem decC_compl {n a : ℕ} : (decC n a)ᶜ = decC n ((2 ^ n - 1) ^^^ a) := by
  ext i; simp [mem_decC, Nat.testBit_xor, i.2]

theorem decC_full (n : ℕ) : decC n (2 ^ n - 1) = univ := by ext i; simp [mem_decC, i.2]

theorem decC_eq_univ_iff {n a : ℕ} (ha : a < 2 ^ n) : decC n a = univ ↔ a = 2 ^ n - 1 := by
  rw [← decC_full n, decC_inj ha (by have := Nat.one_le_two_pow (n := n); omega)]

theorem decC_two_pow {n i : ℕ} (hi : i < n) : decC n (2 ^ i) = {⟨i, hi⟩} := by
  ext j; simp only [mem_decC, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton, Fin.ext_iff]; exact eq_comm

theorem mem_decF {n : ℕ} {l : List ℕ} {A : Finset (Fin n)} :
    A ∈ decF n l ↔ ∃ c ∈ l, decC n c = A := by simp [decF]

theorem decC_mem_decF {n : ℕ} {l : List ℕ} {c : ℕ} (h : c ∈ l) : decC n c ∈ decF n l :=
  mem_decF.2 ⟨c, h, rfl⟩

theorem decF_cons (n c : ℕ) (l : List ℕ) : decF n (c :: l) = insert (decC n c) (decF n l) := by simp [decF]
theorem decF_append (n : ℕ) (l₁ l₂ : List ℕ) : decF n (l₁ ++ l₂) = decF n l₁ ∪ decF n l₂ := by simp [decF]

theorem decF_eq_iff {n : ℕ} {l₁ l₂ : List ℕ} (h₁ : Valid n l₁) (h₂ : Valid n l₂) :
    decF n l₁ = decF n l₂ ↔ (∀ c ∈ l₁, c ∈ l₂) ∧ ∀ c ∈ l₂, c ∈ l₁ := by
  have hmem {l} (hl : Valid n l) {c} (hc : c < 2 ^ n) : decC n c ∈ decF n l ↔ c ∈ l :=
    ⟨fun h => by obtain ⟨d, hd, e⟩ := mem_decF.1 h; rwa [← (decC_inj (hl d hd) hc).1 e], decC_mem_decF⟩
  exact ⟨fun h => ⟨fun c hc => (hmem h₂ (h₁ c hc)).1 (h ▸ decC_mem_decF hc),
      fun c hc => (hmem h₁ (h₂ c hc)).1 (h.symm ▸ decC_mem_decF hc)⟩,
    fun ⟨ha, hb⟩ => by ext A; simp only [mem_decF]; grind⟩

theorem card_decF {n : ℕ} {l : List ℕ} (hl : Valid n l) (hnd : l.Nodup) : #(decF n l) = l.length := by
  rw [decF, List.toFinset_card_of_nodup (hnd.map_on fun a ha b hb e => (decC_inj (hl a ha) (hl b hb)).1 e), List.length_map]

def rootsL (F : List ℕ) : List ℕ := F.filter fun c => F.all fun d => !(c &&& d == c) || d == c

theorem mem_rootsL {F : List ℕ} {c : ℕ} :
    c ∈ rootsL F ↔ c ∈ F ∧ ∀ d ∈ F, c &&& d = c → d = c := by
  simp only [rootsL, List.mem_filter, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq]; grind

theorem decF_rootsL {n : ℕ} {F : List ℕ} (hv : Valid n F) : decF n (rootsL F) = roots (decF n F) := by
  ext A; simp only [roots, mem_filter, mem_decF, mem_rootsL]
  constructor
  · rintro ⟨c, ⟨hc, hmax⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, fun B ⟨d, hd, hde⟩ hsub => by rw [← hde, hmax d hd ((decC_subset_iff (hv c hc)).1 (hde ▸ hsub))]⟩
  · rintro ⟨⟨c, hc, rfl⟩, hmax⟩
    exact ⟨c, ⟨hc, fun d hd hcd => (decC_inj (hv d hd) (hv c hc)).1
      (hmax _ ⟨d, hd, rfl⟩ ((decC_subset_iff (hv c hc)).2 hcd))⟩, rfl⟩

theorem card_roots_decF {n : ℕ} {F : List ℕ} (hv : Valid n F) (hnd : F.Nodup) :
    #(roots (decF n F)) = (rootsL F).length := by
  rw [← decF_rootsL hv, card_decF (fun c hc => hv c (mem_rootsL.1 hc).1) (hnd.filter _)]

def pairsL : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairsL l

private theorem length_pairsL : ∀ l : List ℕ, (pairsL l).length = l.length.choose 2
  | [] => rfl
  | _ :: l => by simp [pairsL, length_pairsL l, Nat.choose_succ_succ]

private theorem mem_pairsL : ∀ {l : List ℕ}, l.Nodup → ∀ {p : ℕ × ℕ}, p ∈ pairsL l →
    p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2
  | [], _, _, h => by simp [pairsL] at h
  | a :: l, hnd, _, h => by
    simp only [pairsL, List.mem_append, List.mem_map, List.nodup_cons] at h hnd
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact ⟨.head _, .tail _ hb, fun e => hnd.1 ((show a = b from e) ▸ hb)⟩
    · obtain ⟨h1, h2, hne⟩ := mem_pairsL hnd.2 h; exact ⟨.tail _ h1, .tail _ h2, hne⟩

private theorem mem_pairsL_of_ne : ∀ {l : List ℕ} {a b : ℕ}, a ∈ l → b ∈ l → a ≠ b →
    (a, b) ∈ pairsL l ∨ (b, a) ∈ pairsL l
  | [], _, _, ha, _, _ => by simp at ha
  | c :: l, a, b, ha, hb, hab => by
    simp only [pairsL, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact .inl (.inl ⟨b, hb', rfl, rfl⟩)
    · exact .inr (.inl ⟨a, ha', rfl, rfl⟩)
    · exact (mem_pairsL_of_ne ha' hb' hab).imp .inr .inr

private theorem roots_pair_of_mem_pairsL {n : ℕ} {F : List ℕ} (hv : Valid n F) (hnd : F.Nodup)
    {p : ℕ × ℕ} (hp : p ∈ pairsL (rootsL F)) :
    decC n p.1 ∈ roots (decF n F) ∧ decC n p.2 ∈ roots (decF n F) ∧ decC n p.1 ≠ decC n p.2 := by
  obtain ⟨h1, h2, hne⟩ := mem_pairsL (hnd.filter _) hp; rw [← decF_rootsL hv]
  exact ⟨decC_mem_decF h1, decC_mem_decF h2, fun h => hne
    ((decC_inj (hv _ (mem_rootsL.1 h1).1) (hv _ (mem_rootsL.1 h2).1)).1 h)⟩

theorem sum_merges_decF {n : ℕ} {F : List ℕ} (hv : Valid n F) (hnd : F.Nodup)
    (hF : IsForest (decF n F)) {M : Type*} [AddCommMonoid M] (g : Finset (Finset (Fin n)) → M) :
    ∑ F' ∈ merges (decF n F), g F' =
      ((pairsL (rootsL F)).map fun p => g (decF n ((p.1 ||| p.2) :: F))).sum := by
  let L := (pairsL (rootsL F)).map fun p => decF n ((p.1 ||| p.2) :: F)
  have hmerges : merges (decF n F) = L.toFinset := by
    ext F'; simp only [merges, L, mem_image, mem_filter, mem_product, List.mem_toFinset, List.mem_map, Prod.exists]
    refine ⟨?_, fun ⟨a, b, hp, e⟩ => by
      obtain ⟨ha, hb, hne⟩ := roots_pair_of_mem_pairsL hv hnd hp
      exact ⟨decC n a, decC n b, ⟨⟨ha, hb⟩, hne⟩, e ▸ by rw [decF_cons, decC_or]⟩⟩
    rintro ⟨A, B, ⟨⟨hA, hB⟩, hAB⟩, rfl⟩; rw [← decF_rootsL hv] at hA hB
    obtain ⟨a, ha, rfl⟩ := mem_decF.1 hA; obtain ⟨b, hb, rfl⟩ := mem_decF.1 hB
    rcases mem_pairsL_of_ne ha hb (fun h => hAB (h ▸ rfl)) with h | h
    · exact ⟨a, b, h, by rw [decF_cons, decC_or]⟩
    · exact ⟨b, a, h, by rw [decF_cons, decC_or, union_comm]⟩
  have hnd' : L.Nodup := List.dedup_eq_self.1 ((List.dedup_sublist _).eq_of_length (by
    rw [← List.card_toFinset, ← hmerges, hF.card_merges, card_roots_decF hv hnd, ← length_pairsL]; simp [L]))
  rw [hmerges, List.sum_toFinset _ hnd', List.map_map]; rfl

theorem merge_props {n : ℕ} {F : List ℕ} (hv : Valid n F) (hnd : F.Nodup)
    (hF : IsForest (decF n F)) {p : ℕ × ℕ} (hp : p ∈ pairsL (rootsL F)) :
    Valid n ((p.1 ||| p.2) :: F) ∧ ((p.1 ||| p.2) :: F).Nodup ∧ IsForest (decF n ((p.1 ||| p.2) :: F)) := by
  obtain ⟨h1, h2, -⟩ := mem_pairsL (hnd.filter _) hp
  obtain ⟨ha, hb, hne⟩ := roots_pair_of_mem_pairsL hv hnd hp
  exact ⟨fun c hc => (List.mem_cons.1 hc).elim (· ▸ Nat.or_lt_two_pow (hv _ (mem_rootsL.1 h1).1) (hv _ (mem_rootsL.1 h2).1)) (hv c),
    List.nodup_cons.2 ⟨fun h => union_not_mem_of_mem_roots ha hb hne (decC_or n p.1 p.2 ▸ decC_mem_decF h), hnd⟩,
    by rw [decF_cons, decC_or]; exact hF.isForest_merge ha hb⟩

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl

def jumpL : ℕ → List ℕ → List (ℚ × List ℕ)
  | 0, F => [(1, F)]
  | j + 1, F => if (rootsL F).length ≤ 1 then [(1, F)] else
      (pairsL (rootsL F)).flatMap fun p => (jumpL j ((p.1 ||| p.2) :: F)).map fun q =>
        ((((rootsL F).length.choose 2 : ℕ) : ℚ)⁻¹ * q.1, q.2)

theorem valid_jumpL {n : ℕ} : ∀ j {F}, Valid n F → F.Nodup → IsForest (decF n F) →
    ∀ q ∈ jumpL j F, Valid n q.2
  | 0, _, hv, _, _, _, hq => by simp [jumpL] at hq; exact hq ▸ hv
  | j + 1, F, hv, hnd, hF, q, hq => by
    unfold jumpL at hq; split_ifs at hq
    · simp at hq; exact hq ▸ hv
    · simp only [List.mem_flatMap, List.mem_map] at hq; obtain ⟨p, hp, q', hq', rfl⟩ := hq
      obtain ⟨hv', hnd', hF'⟩ := merge_props hv hnd hF hp; exact valid_jumpL j hv' hnd' hF' q' hq'

theorem jumpMatrix_pow_decF {n : ℕ} : ∀ (j : ℕ) (F : List ℕ), Valid n F → F.Nodup →
    IsForest (decF n F) → ∀ G : Finset (Finset (Fin n)),
    (jumpMatrix ^ j) (decF n F) G = ((jumpL j F).map fun q => if decF n q.2 = G then (q.1 : ℝ) else 0).sum
  | 0, F, _, _, _, G => by rcases eq_or_ne (decF n F) G with rfl | hG <;> simp_all [jumpL]
  | j + 1, F, hv, hnd, hF, G => by
    by_cases hk : (rootsL F).length ≤ 1
    · rw [jumpMatrix_pow_of_card_roots_le_one (by rw [card_roots_decF hv hnd]; exact hk)]
      rcases eq_or_ne (decF n F) G with rfl | hG <;> simp_all [jumpL, Ne.symm]
    · rw [jumpMatrix_pow_succ_apply (by rw [card_roots_decF hv hnd]; omega),
        sum_merges_decF hv hnd hF, card_roots_decF hv hnd, jumpL, ite_eq_right hk,
        sum_map_flatMap, ← List.sum_map_mul_left]
      congr 1; refine List.map_congr_left fun p hp => ?_
      obtain ⟨hv', hnd', hF'⟩ := merge_props hv hnd hF hp
      rw [jumpMatrix_pow_decF j _ hv' hnd' hF' G, ← List.sum_map_mul_left, List.map_map]
      congr 1; refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply]; split_ifs <;> push_cast <;> ring

theorem sum_range_eq_list {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j ∈ range k, f j = ((List.range k).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]

theorem sum_mul_sum_list {α β : Type*} (A : List α) (B : List β) (f : α → ℝ) (g : β → ℝ) :
    (A.map f).sum * (B.map g).sum = (A.map fun a => (B.map fun b => f a * g b).sum).sum := by
  rw [← List.sum_map_mul_right]; congr 1
  exact List.map_congr_left fun a _ => (List.sum_map_mul_left B g (f a)).symm

def checkF (n : ℕ) (F : List ℕ) : Bool :=
  decide (Valid n F) && decide F.Nodup && F.all (· != 0) &&
    F.all fun c => F.all fun d => (c &&& d == c) || (c &&& d == d) || (c &&& d == 0)

theorem of_checkF {n : ℕ} {F : List ℕ} (h : checkF n F = true) :
    Valid n F ∧ F.Nodup ∧ IsForest (decF n F) := by
  simp only [checkF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, fun A hA => ?_, fun A hA B hB => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_decF.1 hA
    rw [nonempty_iff_ne_empty, show (∅ : Finset (Fin n)) = decC n 0 by ext i; simp [mem_decC],
      ne_eq, decC_inj (h.1.1.1 c hc) (Nat.two_pow_pos n)]; exact h.1.2 c hc
  · obtain ⟨c, hc, rfl⟩ := mem_decF.1 hA; obtain ⟨d, hd, rfl⟩ := mem_decF.1 hB
    rcases h.2 c hc d hd with (h1 | h2) | h3
    · exact .inl ((decC_subset_iff (h.1.1.1 c hc)).2 h1)
    · exact .inr (.inl ((decC_subset_iff (h.1.1.1 d hd)).2 (Nat.and_comm c d ▸ h2)))
    · exact .inr (.inr ((decC_disjoint_iff (h.1.1.1 c hc)).2 h3))

def unrootL (m : ℕ) (F : List ℕ) : List ℕ :=
  let G := F.filter (· != 2 ^ m - 1); G ++ G.map ((2 ^ m - 1) ^^^ ·)

theorem decF_unrootL {m : ℕ} {F : List ℕ} (hv : Valid m F) :
    decF m (unrootL m F) = unroot (decF m F) := by
  have h1 : decF m (F.filter (· != 2 ^ m - 1)) = (decF m F).erase univ := by
    ext A; simp only [mem_decF, List.mem_filter, bne_iff_ne, ne_eq, mem_erase]
    exact ⟨fun ⟨c, ⟨hc, hne⟩, e⟩ => ⟨fun h => hne ((decC_eq_univ_iff (hv c hc)).1 (e.trans h)), c, hc, e⟩,
      fun ⟨hne, c, hc, e⟩ => ⟨c, ⟨hc, fun h => hne (e.symm.trans ((decC_eq_univ_iff (hv c hc)).2 h))⟩, e⟩⟩
  have h2 (l : List ℕ) : decF m (l.map ((2 ^ m - 1) ^^^ ·)) = (decF m l).image compl := by
    ext A; simp only [mem_decF, List.mem_map, mem_image, exists_exists_and_eq_and, ← decC_compl]
  rw [unrootL, decF_append, h1, h2, h1, unroot]

def coversB (m : ℕ) (F : List ℕ) : Bool := F.foldr (· ||| ·) 0 == 2 ^ m - 1

theorem lineages_eq_univ_of_coversB {m : ℕ} {F : List ℕ} (h : coversB m F = true) :
    lineages (decF m F) = univ := by
  have hlin (l : List ℕ) : lineages (decF m l) = decC m (l.foldr (· ||| ·) 0) := by
    induction l with
    | nil => ext i; simp [lineages, decF, mem_decC]
    | cons c l ih => rw [decF_cons, lineages, sup_insert, ← lineages, ih, List.foldr_cons, decC_or]; rfl
  simp only [coversB, beq_iff_eq] at h; rw [hlin, h, decC_full]

end ADR11.Computation
