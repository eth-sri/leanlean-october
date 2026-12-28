module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterSplitRam
public import Chazelle.Core.ClusterSplitMath
public import Chazelle.Core.ClusterTrees

/-!
# WP-I, part 33: the split step is correct

The mathematics connecting the RAM split step (`ClusterSplitRam.lean`) to the typed separator
(`ClusterSplitMath.lean`) and to the work-stack invariant (`ClusterStack.lean`):

* `iterate_parentN`, `anc_window`: the ancestors of `u` in a window of levels are the vertices
  `up^[lu - t + i] u` marked by `markStmt`;
-/

namespace Chazelle.Core.Cluster

open Chazelle.Separator Chazelle.Separator.CombMap

@[expose] public section

section window

variable {upN : ℕ → ℕ}

variable {μ N : ℕ} {F : Type} {M : CombMap (Fin μ) F (Fin N)} (T : SpanTree M)

section
variable (hup : ∀ v : Fin μ, upN v = T.parent v)
include hup

/-- The parent map on numbers. -/
theorem iterate_parentN (n : ℕ)
    (u : Fin μ) : upN^[n] u = ((T.parent^[n] u)) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, hup, ih, Function.iterate_succ_apply]

/-- **The marked ancestors in a level window.** -/
theorem anc_window (x u : Fin μ)
    {lbot ltop : ℕ} (hx : lbot ≤ T.level x ∧ T.level x ≤ ltop) :
    (lbot ≤ min (T.level u) ltop ∧ ∃ i, i < min (T.level u) ltop + 1 - lbot ∧
      x = upN^[T.level u - min (T.level u) ltop + i] u) ↔ T.IsAnc x u := by
  constructor
  · grind [iterate_parentN, SpanTree.IsAnc]
  · rintro ⟨n, hn⟩
    -- `x` is the ancestor `lu - level x` levels up
    have hlev := T.level_iterate_parent n u
    rw [hn] at hlev
    have hxu : T.level x ≤ T.level u := by
      omega
    refine ⟨by omega, min (T.level u) ltop - T.level x, by omega, ?_⟩
    rw [iterate_parentN T hup, show T.level u - min (T.level u) ltop +
      (min (T.level u) ltop - T.level x) = T.level u - T.level x by omega, show T.parent^[T.level u - T.level x] u = x by
        by_cases hnl : n ≤ T.level u
        · grind
        · have h1 : T.parent^[n] u = T.root := auto T.iterate_parent_eq_root
          have h2 : T.parent^[T.level u - T.level x] u = T.root :=
            auto T.iterate_parent_eq_root
          omega]

end

end window

/-! ## The three passes -/

section passes

variable {W : ℕ}

/-- One pass in the slot layout: its effect on `ACT`, `POS` and the rest. -/
theorem pass_spec {S : SS} {A0 U : ℕ} (hL : S.Lay A0 U W) {m : ℕ → ℕ} {sel : ℕ → Prop}
    {lo hi e : ℕ} (hlh : lo ≤ hi) (hhi : hi ≤ S.μ) (_hloe : lo ≤ e)
    (hit : ∀ i, lo ≤ i → i < hi → m (S.bTMP + i) < S.μ)
    (hinj : ∀ i i', lo ≤ i → i < hi → lo ≤ i' → i' < hi → m (S.bTMP + i) = m (S.bTMP + i') →
      i = i')
    (hle : e + cntS sel lo hi ≤ hi) :
    (∀ i, lo ≤ i → i < hi → sel i →
      (passMem m sel S.bACT S.bPOS S.bTMP lo e (hi - lo)).1 (S.bACT + (e + cntS sel lo i)) =
        m (S.bTMP + i)) ∧
    (∀ i, lo ≤ i → i < hi → sel i →
      (passMem m sel S.bACT S.bPOS S.bTMP lo e (hi - lo)).1 (S.bPOS + m (S.bTMP + i)) =
        e + cntS sel lo i) ∧
    (∀ a, ¬ (S.bACT + e ≤ a ∧ a < S.bACT + (e + cntS sel lo hi)) →
      (∀ i, lo ≤ i → i < hi → sel i → a ≠ S.bPOS + m (S.bTMP + i)) →
      (passMem m sel S.bACT S.bPOS S.bTMP lo e (hi - lo)).1 a = m a) ∧
    (passMem m sel S.bACT S.bPOS S.bTMP lo e (hi - lo)).2 = e + cntS sel lo hi := by
  have := hL.hACT; have := hL.hPOS; have := hL.hμU; have hj : lo + (hi - lo) = hi := by omega
  have hdAP : ∀ i, lo ≤ i → i < lo + (hi - lo) → ∀ p, e ≤ p →
      p < e + cntS sel lo (lo + (hi - lo)) → S.bPOS + m (S.bTMP + i) ≠ S.bACT + p := by
    grind
  refine ⟨fun i h1 h2 hs => auto passMem_act (hi - lo) hdAP i,
    fun i h1 h2 hs => auto passMem_pos (hi - lo) hdAP
      _ i,
    fun a h1 h2 => auto passMem_keep (hi - lo), by rw [passMem_ptr_eq, hj]⟩

/-- **The three passes**: each class lands in its range of `ACT`, the positions of its items are
recorded, nothing else changes. -/
theorem passes_spec {S : SS} {A0 U : ℕ} (hL : S.Lay A0 U W) {m : ℕ → ℕ} {lo hi f : ℕ}
    (hlh : lo ≤ hi) (hhi : hi ≤ S.μ) (hit : ∀ i, lo ≤ i → i < hi → m (S.bTMP + i) < S.μ)
    (hinj : ∀ i i', lo ≤ i → i < hi → lo ≤ i' → i' < hi → m (S.bTMP + i) = m (S.bTMP + i') →
      i = i')
    (hsum : cntS (SelI m S f f) lo hi + cntS (SelI m S (2 * S.N + m (S.bFP + f)) f) lo hi +
      cntS (SelI m S (S.N + f) f) lo hi ≤ hi - lo) :
    let s0 := SelI m S f f
    let s1 := SelI m S (2 * S.N + m (S.bFP + f)) f
    let s2 := SelI m S (S.N + f) f
    let e1 := lo + cntS s0 lo hi
    let e2 := e1 + cntS s1 lo hi
    let e3 := e2 + cntS s2 lo hi
    (∀ i, lo ≤ i → i < hi → s0 i →
      (passC m S lo hi f).1 (S.bACT + (lo + cntS s0 lo i)) = m (S.bTMP + i)) ∧
    (∀ i, lo ≤ i → i < hi → s1 i →
      (passC m S lo hi f).1 (S.bACT + (e1 + cntS s1 lo i)) = m (S.bTMP + i)) ∧
    (∀ i, lo ≤ i → i < hi → s2 i →
      (passC m S lo hi f).1 (S.bACT + (e2 + cntS s2 lo i)) = m (S.bTMP + i)) ∧
    (∀ a, ¬ (S.bACT + lo ≤ a ∧ a < S.bACT + e3) →
      (∀ i, lo ≤ i → i < hi → (s0 i ∨ s1 i ∨ s2 i) → a ≠ S.bPOS + m (S.bTMP + i)) →
      (passC m S lo hi f).1 a = m a) ∧
    (passC m S lo hi f).2 = e3 ∧
    ((∀ i t t', lo ≤ i → i < hi → ((t = 0 ∧ s0 i) ∨ (t = 1 ∧ s1 i) ∨ (t = 2 ∧ s2 i)) →
      ((t' = 0 ∧ s0 i) ∨ (t' = 1 ∧ s1 i) ∨ (t' = 2 ∧ s2 i)) → t = t') →
      (∀ i, lo ≤ i → i < hi → s0 i →
        (passC m S lo hi f).1 (S.bPOS + m (S.bTMP + i)) = lo + cntS s0 lo i) ∧
      (∀ i, lo ≤ i → i < hi → s1 i →
        (passC m S lo hi f).1 (S.bPOS + m (S.bTMP + i)) = e1 + cntS s1 lo i) ∧
      (∀ i, lo ≤ i → i < hi → s2 i →
        (passC m S lo hi f).1 (S.bPOS + m (S.bTMP + i)) = e2 + cntS s2 lo i)) := by
  intro s0 s1 s2 e1 e2 e3
  have hsum' : cntS s0 lo hi + cntS s1 lo hi + cntS s2 lo hi ≤ hi - lo := hsum
  have_he1_2
  clear_value e1 e2 e3
  have := hL.hACT; have := hL.hPOS; have := hL.hμU; have := hL.hTMP
  -- pass A
  obtain ⟨a1, a2, a3, a4⟩ := auto pass_spec (sel := s0) hL hlh hhi le_rfl hit hinj
  have hA1 : (passA m S lo hi f).1 = (passMem m s0 S.bACT S.bPOS S.bTMP lo lo (hi - lo)).1 := rfl
  have tA : ∀ i, lo ≤ i → i < hi → (passA m S lo hi f).1 (S.bTMP + i) = m (S.bTMP + i) := by
    grind [passA]
  obtain ⟨b1, b2, b3, b4⟩ := auto pass_spec (sel := s1) (e := e1) hL (m := (passA m S lo hi f).1) hlh hhi
  have hB1 : (passB m S lo hi f).1 =
      (passMem (passA m S lo hi f).1 s1 S.bACT S.bPOS S.bTMP lo e1 (hi - lo)).1 := by
    grind [passB, passA]
  have tB : ∀ i, lo ≤ i → i < hi → (passB m S lo hi f).1 (S.bTMP + i) = m (S.bTMP + i) := by
    grind [passB, passA]
  obtain ⟨c1, c2, c3, c4⟩ := auto pass_spec (sel := s2) (e := e2) hL (m := (passB m S lo hi f).1) hlh hhi
  have hC1 : (passC m S lo hi f).1 =
      (passMem (passB m S lo hi f).1 s2 S.bACT S.bPOS S.bTMP lo e2 (hi - lo)).1 := by
    unfold passC; grind [passB, passA]
  have hC2 : (passC m S lo hi f).2 = e3 := by grind [passC, passB, passA]
  have hlt : ∀ sel i, lo ≤ i → i < hi → sel i → cntS sel lo i < cntS sel lo hi :=
    fun sel i h1 h2 h3 => auto cntS_lt
  refine ⟨fun i h1 h2 hs => ?_, fun i h1 h2 hs => ?_, fun i h1 h2 hs => ?_, fun a h1 h2 => ?_,
    hC2, fun huniq => ⟨fun i h1 h2 hs => ?_, fun i h1 h2 hs => ?_, fun i h1 h2 hs => ?_⟩⟩
  · rw [hC1, auto c3 _ _ fun i' b c d => by grind, hB1,
      auto b3 _ _ fun i' b c d => by grind, hA1,
      auto a1 i]
  · grind [passB, passA]
  · grind
  · rw [hC1, auto c3 a,
      hB1, auto b3 a,
      hA1, auto a3 a]
  · have hn1 : ¬ s1 i := fun h => auto absurd (auto huniq i 0 1 h1 h2 (Or.inl ⟨rfl, hs⟩))
    have hn2 : ¬ s2 i := fun h => auto absurd (auto huniq i 0 2)
    rw [hC1, auto c3, hB1,
      auto b3, hA1, auto a2 i]
  · have hn2 : ¬ s2 i := fun h => auto absurd (auto huniq i 1 2 h1 h2 (Or.inr (Or.inl ⟨rfl, hs⟩)))
    rw [hC1, auto c3, hB1, ← tA i h1 h2, auto b2 i]
  · rw [hC1, ← tB i h1 h2, auto c2 i]
