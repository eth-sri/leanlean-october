module

public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterSplitStep

/-!
# WP-I, part 37: the memory after the passes and the release of the separator

* `cntS3_le`: three pairwise exclusive selections select at most the whole segment;
* `stepMem`: the memory after the three class passes and `sepMem`, region by region.
-/

namespace Chazelle.Core.Cluster

@[expose] public section

variable {s0 s1 s2 mk : ℕ → Prop} {lo hi b bS s a A0 U f : ℕ} {m m' m2 : ℕ → ℕ}

open Classical in
/-- Three pairwise exclusive selections select at most the positions of the segment. -/
theorem cntS3_le
    (h : ∀ i, lo ≤ i → i < hi → ¬ (s0 i ∧ s1 i) ∧ ¬ (s0 i ∧ s2 i) ∧ ¬ (s1 i ∧ s2 i)) :
    cntS s0 lo hi + cntS s1 lo hi + cntS s2 lo hi ≤ hi - lo := by
  classical
  unfold cntS
  rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      grind), ← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      grind), ← Nat.card_Ico]
  refine Finset.card_le_card fun i hi' => ?_
  rcases Finset.mem_union.mp hi' with h01 | h2
  · rcases Finset.mem_union.mp h01 with h0 | h1
    · exact (Finset.mem_filter.mp h0).1
    · exact (Finset.mem_filter.mp h1).1
  · exact (Finset.mem_filter.mp h2).1

/-- The stack does not read above its top. -/
theorem stkList_congr (n : ℕ)
    (h : ∀ x, b ≤ x → x < b + 2 * n → m' x = m x) : stkList m' b n = stkList m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    grind [stkList]

/-- The pushed entry, if any. -/
def optSeg (s a b : ℕ) : List (ℕ × ℕ) := if s < b - a then [(a, b)] else []

/-- **One push** on the stored stack. -/
theorem pushF_stk {q : (ℕ → ℕ) × ℕ} {L : List (ℕ × ℕ)}
    (hL : L = stkList q.1 bS L.length) (htp : q.2 = 2 * L.length) :
    optSeg s a b ++ L = stkList (pushF bS s a b q).1 bS (optSeg s a b ++ L).length ∧
      (pushF bS s a b q).2 = 2 * (optSeg s a b ++ L).length ∧
      ∀ x, (x < bS + q.2 ∨ bS + 2 * (optSeg s a b ++ L).length ≤ x) →
        (pushF bS s a b q).1 x = q.1 x := by
  unfold pushF optSeg
  by_cases hs : s < b - a
  · simp only [ite_eq_left hs, List.singleton_append, List.length_cons]
    grind [stkList, stkList_congr]
  grind

section

variable {W : ℕ}

open Classical in
/-- **The memory after the passes and the release of the separator.** -/
theorem stepMem {S : SS} (hL : S.Lay A0 U W)
 (hlh : lo ≤ hi) (hhi : hi ≤ S.μ)
    (hact : ∀ i, lo ≤ i → i < hi → m (S.bACT + i) < S.μ)
    (hinj : ∀ i i', lo ≤ i → i < hi → lo ≤ i' → i' < hi → m (S.bACT + i) = m (S.bACT + i') →
      i = i')
    (h2tmp : ∀ i, lo ≤ i → i < hi → m2 (S.bTMP + i) = m (S.bACT + i))
    (h2df : ∀ i, lo ≤ i → i < hi → (m2 (S.bDF + m (S.bACT + i)) = 1 ↔ mk i))
    (hsum : cntS (SelI m2 S f f) lo hi + cntS (SelI m2 S (2 * S.N + m2 (S.bFP + f)) f) lo hi +
      cntS (SelI m2 S (S.N + f) f) lo hi ≤ hi - lo)
    (huniq : ∀ i, lo ≤ i → i < hi → ¬ (SelI m2 S f f i ∧ SelI m2 S (2 * S.N + m2 (S.bFP + f)) f i) ∧
      ¬ (SelI m2 S f f i ∧ SelI m2 S (S.N + f) f i) ∧
      ¬ (SelI m2 S (2 * S.N + m2 (S.bFP + f)) f i ∧ SelI m2 S (S.N + f) f i))
    (hsmk : ∀ i, lo ≤ i → i < hi → (SelI m2 S f f i ∨ SelI m2 S (2 * S.N + m2 (S.bFP + f)) f i ∨
      SelI m2 S (S.N + f) f i) → ¬ mk i) :
    let s0 := SelI m2 S f f
    let s1 := SelI m2 S (2 * S.N + m2 (S.bFP + f)) f
    let s2 := SelI m2 S (S.N + f) f
    let e1 := lo + cntS s0 lo hi
    let e2 := e1 + cntS s1 lo hi
    let e3 := e2 + cntS s2 lo hi
    let mS := sepMem (passC m2 S lo hi f).1 S.bTMP S.bPOS S.bDF S.μ lo (hi - lo)
    (∀ x, ¬ (S.bACT + lo ≤ x ∧ x < S.bACT + e3) → ¬ (S.bPOS ≤ x ∧ x < S.bPOS + S.μ) →
      mS x = m2 x) ∧
    (∀ i, lo ≤ i → i < hi → s0 i → mS (S.bACT + (lo + cntS s0 lo i)) = m (S.bACT + i)) ∧
    (∀ i, lo ≤ i → i < hi → s1 i → mS (S.bACT + (e1 + cntS s1 lo i)) = m (S.bACT + i)) ∧
    (∀ i, lo ≤ i → i < hi → s2 i → mS (S.bACT + (e2 + cntS s2 lo i)) = m (S.bACT + i)) ∧
    (∀ i, lo ≤ i → i < hi → mk i → mS (S.bPOS + m (S.bACT + i)) = S.μ) ∧
    (∀ i, lo ≤ i → i < hi → s0 i → mS (S.bPOS + m (S.bACT + i)) = lo + cntS s0 lo i) ∧
    (∀ i, lo ≤ i → i < hi → s1 i → mS (S.bPOS + m (S.bACT + i)) = e1 + cntS s1 lo i) ∧
    (∀ i, lo ≤ i → i < hi → s2 i → mS (S.bPOS + m (S.bACT + i)) = e2 + cntS s2 lo i) ∧
    (∀ w, w < S.μ → (∀ i, lo ≤ i → i < hi → m (S.bACT + i) ≠ w) →
      mS (S.bPOS + w) = m2 (S.bPOS + w)) ∧
    (passC m2 S lo hi f).2 = e3 := by
  intro s0 s1 s2 e1 e2 e3 mS
  have_hL_5
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := passes_spec hL hlh hhi (by grind) (by grind) hsum
  obtain ⟨P0, P1, P2⟩ := A6 (by grind)
  set mP := (passC m2 S lo hi f).1 with hmP
  -- `TMP` and the marks are untouched by the passes
  have hPt : ∀ i, lo ≤ i → i < hi → mP (S.bTMP + i) = m (S.bACT + i) := by
    intro i a b
    grind
  have hPd : ∀ i, lo ≤ i → i < hi → mP (S.bDF + m (S.bACT + i)) = m2 (S.bDF + m (S.bACT + i)) := by
    intro i a b
    exact A4 _ (by omega) fun i' c d _ => by grind
  -- the release condition
  have hrel : ∀ x, (∃ i, lo ≤ i ∧ i < lo + (hi - lo) ∧ mP (S.bDF + mP (S.bTMP + i)) = 1 ∧
      x = S.bPOS + mP (S.bTMP + i)) ↔ ∃ i, lo ≤ i ∧ i < hi ∧ mk i ∧ x = S.bPOS + m (S.bACT + i) := by
    intro x
    constructor
    · rintro ⟨i, a, b, c, d⟩
      rwd [hPt] at c d
      exact ⟨i, a, by omega, by grind, d⟩
    · rintro ⟨i, a, b, c⟩
      refine ⟨i, a, by omega, ?_, by grind⟩
      rw [hPt i a b, hPd i a b]; grind
  have hmS : ∀ x, mS x = if ∃ i, lo ≤ i ∧ i < hi ∧ mk i ∧ x = S.bPOS + m (S.bACT + i)
      then S.μ else mP x := by
    intro x
    show sepMem mP S.bTMP S.bPOS S.bDF S.μ lo (hi - lo) x = _
    rw [sepMem_apply]
    by_cases h : ∃ i, lo ≤ i ∧ i < hi ∧ mk i ∧ x = S.bPOS + m (S.bACT + i)
    · rw [ite_eq_left ((hrel x).mpr h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((hrel x).mp h'), ite_eq_right h]
  have hnotmk : ∀ i, lo ≤ i → i < hi → (s0 i ∨ s1 i ∨ s2 i) →
      ¬ ∃ i', lo ≤ i' ∧ i' < hi ∧ mk i' ∧ S.bPOS + m (S.bACT + i) = S.bPOS + m (S.bACT + i') := by
    grind
  refine ⟨fun x h1 h2 => ?_, fun i a b h => ?_, fun i a b h => ?_, fun i a b h => ?_,
    fun i a b h => ?_, fun i a b h => ?_, fun i a b h => ?_, fun i a b h => ?_,
    fun w hw hn => ?_, A5⟩
  · rw [hmS, ite_eq_right ((show ∀ x, ¬ (S.bPOS ≤ x ∧ x < S.bPOS + S.μ) →
      ¬ ∃ i, lo ≤ i ∧ i < hi ∧ mk i ∧ x = S.bPOS + m (S.bACT + i) by
        rintro x hx ⟨i, a, b, -, rfl⟩
        grind) x h2)]
    exact A4 x h1 fun i c d _ => by grind
  · have := cntS_lt a b h
    grind
  · have := cntS_lt a b h
    grind
  · have := cntS_lt a b h
    grind
  · rw [hmS, ite_eq_left ⟨i, a, b, h, rfl⟩]
  · rw [hmS, ite_eq_right (hnotmk i a b (Or.inl h)), ← h2tmp i a b, P0 i a b h]
  · rw [hmS, ite_eq_right (hnotmk i a b (by grind)), ← h2tmp i a b, P1 i a b h]
  · rw [hmS, ite_eq_right (hnotmk i a b (by grind)), ← h2tmp i a b, P2 i a b h]
  · rw [hmS, ite_eq_right (by grind)]
    refine A4 _ (by omega) fun i c d _ => ?_
    grind
