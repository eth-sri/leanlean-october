module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Contracts
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Recursion

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

section memory
variable {μ μ' : ℕ → ℤ} {fr V m np pr cnt s len : ℕ} {S : Finset ℤ} {e : Env} {X : Slot} {a : NodeArgs}

theorem SetAt.kept (h : SetAt μ s len S) (hb : s + len ≤ fr) (hk : Kept μ μ' fr) : SetAt μ' s len S :=
  let ⟨L, hL, hs, hn, ht⟩ := h; ⟨L, hL, hs.congr fun _ hi => hk _ (by omega), hn, ht⟩

theorem SetAt.card (h : SetAt μ s len S) : #S = len :=
  let ⟨_, hL, _, hn, ht⟩ := h; ht ▸ (List.toFinset_card_of_nodup hn).trans hL

theorem SetAt.eq_empty (h : SetAt μ s len S) (h0 : len = 0) : S = ∅ :=
  Finset.card_eq_zero.1 (h.card.trans h0)

theorem card_heavy_le (h : SetAt μ s len S) (M : ℕ) : #(ChanHe.heavy S M) ≤ len :=
  h.card ▸ Finset.card_le_card (heavy_subset S M)

theorem Env.Ok.kept (h : e.Ok μ) (hk : Kept μ μ' e.fr) : e.Ok μ' :=
  { h with
    primes := ⟨h.primes.1, h.primes.2.congr fun _ hi => hk _ (by
      have := h.belowPr; have := h.primes.1; simp only [List.length_map, Finset.length_sort] at hi; omega)⟩
    zero := fun _ hr => (hk _ (by have := h.belowCnt; omega)).trans (h.zero _ hr) }

theorem Slot.Ok.kept (h : X.Ok μ e) (hk : Kept μ μ' e.fr) : X.Ok μ' e :=
  { h with set := h.set.kept h.below hk }

theorem NodeMem.kept (h : NodeMem μ a) (hk : Kept μ μ' a.fr) : NodeMem μ' a :=
  ⟨h.envOk.kept hk, h.set₁.kept hk, h.set₂.kept hk, h.set₃.kept hk⟩

theorem Slot.Ok.bucket (h : X.Ok μ e) (he : e.Ok μ) {M : ℕ} (hM : 1 ≤ M) (hMm : M ≤ e.m * e.m) :
    BucketMem μ e.fr e.V M X.addr X.len e.cnt (e.m * e.m) X.set :=
  ⟨hM, hMm, h.bdd, h.set, he.zero, h.below, he.belowCnt, h.apart⟩

@[simp] def Env.push (e : Env) (len : ℕ) : Env := { e with fr := e.fr + len }
@[simp] def Slot.heavy (X : Slot) (fr M : ℕ) : Slot := ⟨fr, #(ChanHe.heavy X.set M), ChanHe.heavy X.set M⟩
@[simp] def NodeArgs.push (a : NodeArgs) (len : ℕ) : NodeArgs := { a with toEnv := a.toEnv.push len }
@[simp] def NodeArgs.child₁ (a : NodeArgs) (M : ℕ) : NodeArgs := { a with toEnv := a.toEnv.push a.X₁.len, X₁ := a.X₁.heavy a.fr M }
@[simp] def NodeArgs.child₂ (a : NodeArgs) (M : ℕ) : NodeArgs := { a with toEnv := a.toEnv.push a.X₂.len, X₂ := a.X₂.heavy a.fr M }
@[simp] def NodeArgs.child₃ (a : NodeArgs) (M : ℕ) : NodeArgs := { a with toEnv := a.toEnv.push a.X₃.len, X₃ := a.X₃.heavy a.fr M }

theorem Env.Ok.push (h : e.Ok μ) (hk : KeptBut μ μ' (e.fr + len) e.fr len) : (e.push len).Ok μ' :=
  { h.kept (hk.mono fun _ _ => by omega) with
    belowPr := h.belowPr.trans (Nat.le_add_right _ _), belowCnt := h.belowCnt.trans (Nat.le_add_right _ _) }

theorem Slot.Ok.push (h : X.Ok μ e) (hk : KeptBut μ μ' (e.fr + len) e.fr len) : X.Ok μ' (e.push len) :=
  { h.kept (hk.mono fun _ _ => by omega) with below := h.below.trans (Nat.le_add_right _ _) }

theorem NodeMem.push (h : NodeMem μ a) (hk : KeptBut μ μ' (a.fr + len) a.fr len) : NodeMem μ' (a.push len) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.push hk, h.set₃.push hk⟩

theorem Slot.Ok.heavy (h : X.Ok μ e) (he : e.Ok μ) {M : ℕ}
    (hs : SetAt μ' e.fr #(ChanHe.heavy X.set M) (ChanHe.heavy X.set M)) :
    (X.heavy e.fr M).Ok μ' (e.push X.len) :=
  ⟨hs, (card_heavy_le h.set M).trans h.le, h.bdd.mono (heavy_subset _ _),
    Nat.add_le_add_left (card_heavy_le h.set M) _, Or.inr he.belowCnt⟩

theorem NodeMem.child₁ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₁.len) a.fr a.X₁.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₁.set M) (ChanHe.heavy a.X₁.set M)) : NodeMem μ' (a.child₁ M) :=
  ⟨h.envOk.push hk, h.set₁.heavy h.envOk hs, h.set₂.push hk, h.set₃.push hk⟩

theorem NodeMem.child₂ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₂.len) a.fr a.X₂.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₂.set M) (ChanHe.heavy a.X₂.set M)) : NodeMem μ' (a.child₂ M) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.heavy h.envOk hs, h.set₃.push hk⟩

theorem NodeMem.child₃ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₃.len) a.fr a.X₃.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₃.set M) (ChanHe.heavy a.X₃.set M)) : NodeMem μ' (a.child₃ M) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.push hk, h.set₃.heavy h.envOk hs⟩

theorem CtxAt.kept {cx Λ : ℕ} (h : CtxAt μ cx V m Λ np pr cnt) (hb : cx + 6 ≤ fr) (hk : Kept μ μ' fr) :
    CtxAt μ' cx V m Λ np pr cnt :=
  h.congr fun _ hi => hk _ (by simp at hi; omega)

end memory

theorem mul_le_wordNeed {x y z n V M : ℕ} (hx : x ≤ (n + 1) ^ 2) (hy : y ≤ M + 1) (hz : z ≤ 64 * (V + 1)) :
    x * y * z ≤ wordNeed n V M := by
  unfold wordNeed; calc x * y * z ≤ (n + 1) ^ 2 * (M + 1) * (64 * (V + 1)) := by gcongr
    _ = _ := by ring

theorem mul_le_word {lim : Limits} {x y z n V M : ℕ} (h : ((wordNeed n V M : ℕ) : ℤ) ≤ lim.word)
    (hx : x ≤ (n + 1) ^ 2) (hy : y ≤ M + 1) (hz : z ≤ 64 * (V + 1)) : (x : ℤ) * y * z ≤ lim.word :=
  le_trans (by exact_mod_cast mul_le_wordNeed hx hy hz) h

theorem le_word_of_le {lim : Limits} {y n V M : ℕ} (h : ((wordNeed n V M : ℕ) : ℤ) ≤ lim.word)
    (hy : y ≤ M + 1) : (y : ℤ) ≤ lim.word := by
  simpa using mul_le_word (x := 1) (z := 1) h (Nat.one_le_pow _ _ (by omega)) hy (by omega)

theorem wordNeed_mono {n n' V M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') : wordNeed n V M ≤ wordNeed n' V M' := by
  unfold wordNeed; gcongr

end Light.Sec3.ChanHe
