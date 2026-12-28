module

public import Chazelle.Auto
public import Chazelle.Separator.Cotree

/-!
# Lemma 3.6 (WP-H), part 3: planarity of two-page book maps

The preprocessing of Lemma 3.6 hands `ClusterSpec` a planar map (`PlanarMapAt`).  The map is
drawn as a **two-page book**: its vertices `0, …, N-1` lie on a circle (the *spine*, a cycle), the
*inner* chords are drawn inside the circle and the *outer* chords outside; the chords of one page
do not cross.  This file builds the combinatorial map of such a drawing and proves it planar.

## The rotation (`csucc`)

A generic construction: darts carry a vertex `g d` and a key `k d` that is injective on each
vertex; the rotation sends a dart to the dart of the next larger key at its vertex, cyclically
(`csucc`, a permutation `csuccPerm` whose cycles are exactly the vertices).

## The book map (`BookData`)

At vertex `x` the darts are ordered by the key: the forward spine dart (to `x + 1`, key `0`), the
inner chords by increasing offset of their other end, the backward spine dart (to `x - 1`, key
`N - 1`), the outer chords by decreasing offset.

## Planarity (`BookData.planar`)

By Euler's inequality (`CombMap.planar_iff`) it suffices to exhibit `E - V + 2` faces.  Each dart
gets a *label*: its page and the set of chords of that page enclosing the face on its left
(`Enc`, `Sup`, `SSup`).  The label is invariant under the face permutation (a case analysis at
the head of the dart, using the non-crossing condition: `label_fperm`), and the `|I| + |O| + 2`
labels `(inner, Sup c)`, `(inner, ∅)`, `(outer, Sup c)`, `(outer, ∅)` are attained and distinct.
-/

namespace Chazelle.Core

@[expose] public section

namespace OracleBook

open Equiv Finset

/-! ## The cyclic successor by key -/

section CSucc

variable {D : Type*} [Fintype D] [DecidableEq D] (g k : D → ℕ)

/-- The darts at the vertex of `d` with a larger key. -/
def above (d : D) : Finset D := Finset.univ.filter fun e => g e = g d ∧ k d < k e

/-- The darts at the vertex of `d`. -/
def fiber (d : D) : Finset D := Finset.univ.filter fun e => g e = g d

omit [DecidableEq D] in
theorem mem_fiber_self (d : D) : d ∈ fiber g d := by simp [fiber]

/-- A dart of minimal key in a nonempty set. -/
noncomputable def pickMin (s : Finset D) (hs : s.Nonempty) : D :=
  Classical.choose (s.exists_min_image k hs)

omit [Fintype D] [DecidableEq D] in
theorem pickMin_spec (s : Finset D) (hs : s.Nonempty) :
    pickMin k s hs ∈ s ∧ ∀ f ∈ s, k (pickMin k s hs) ≤ k f :=
  Classical.choose_spec (s.exists_min_image k hs)

/-- **The cyclic successor**: the dart of the next larger key at the same vertex, or the dart of
the smallest key if `d` has the largest. -/
noncomputable def csucc (d : D) : D :=
  if h : (above g k d).Nonempty then pickMin k _ h
  else pickMin k (fiber g d) ⟨d, mem_fiber_self g d⟩

omit [DecidableEq D] in
/-- Characterisation of the cyclic successor. -/
theorem csucc_spec (d : D) : g (csucc g k d) = g d ∧
    ((k d < k (csucc g k d) ∧ ∀ f, g f = g d → k d < k f → k (csucc g k d) ≤ k f) ∨
      ((∀ f, g f = g d → k f ≤ k d) ∧ ∀ f, g f = g d → k (csucc g k d) ≤ k f)) := by
  unfold csucc
  split_ifs with h
  · grind [above, pickMin_spec]
  · obtain ⟨hm, hmin⟩ := pickMin_spec k (fiber g d) ⟨d, mem_fiber_self g d⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
    refine ⟨hm, Or.inr ⟨fun f hf => ?_, hmin⟩⟩
    by_contra hlt
    exact h ⟨f, by grind [above]⟩

variable {g k}

/-- The key is injective on each vertex. -/
def KeyInj (g k : D → ℕ) : Prop := ∀ a b, g a = g b → k a = k b → a = b

section
variable (hinj : KeyInj g k)
include hinj

omit [DecidableEq D] in
/-- **Uniqueness**: a dart with the characterising property is the cyclic successor. -/
theorem csucc_eq {d e : D} (he : g e = g d)
    (h : (k d < k e ∧ ∀ f, g f = g d → k d < k f → k e ≤ k f) ∨
      ((∀ f, g f = g d → k f ≤ k d) ∧ ∀ f, g f = g d → k e ≤ k f)) : csucc g k d = e := by
  obtain ⟨hg, hs⟩ := csucc_spec g k d
  refine hinj _ _ (hg.trans he.symm) ?_
  grind

omit [DecidableEq D] in
/-- The cyclic successor is injective. -/
theorem csucc_injective : Function.Injective (csucc g k) := by
  intro a b hab
  obtain ⟨ha, hsa⟩ := csucc_spec g k a
  obtain ⟨hb, hsb⟩ := csucc_spec g k b
  rw [hab] at ha hsa
  refine hinj a b (ha.symm.trans hb) ?_
  grind

end

/-- The rotation as a permutation. -/
noncomputable def csuccPerm (hinj : KeyInj g k) : Perm D :=
  Equiv.ofBijective (csucc g k) (Finite.injective_iff_bijective.1 (csucc_injective hinj))

omit [DecidableEq D] in
@[simp] theorem csuccPerm_apply (hinj : KeyInj g k) (d : D) : csuccPerm hinj d = csucc g k d :=
  rfl

omit [DecidableEq D] in
/-- The rotation preserves vertices. -/
theorem g_csucc (d : D) : g (csucc g k d) = g d := (csucc_spec g k d).1

omit [DecidableEq D] in
/-- **The rotation cycles are the vertices.** -/
theorem csucc_sameCycle (hinj : KeyInj g k) {d e : D} (h : g d = g e) :
    (csuccPerm hinj).SameCycle d e := by
  -- the dart of smallest key at the vertex
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (fiber g d) k ⟨d, mem_fiber_self g d⟩
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
  have key : ∀ n, ∀ x, g x = g d → k x ≤ n → (csuccPerm hinj).SameCycle m x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx hxn
    by_cases hlow : ∃ f, g f = g d ∧ k f < k x
    · -- the predecessor `p` of `x`
      obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun f => g f = g d ∧ k f < k x) k
        (by obtain ⟨f, hf⟩ := hlow; exact ⟨f, by grind⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hpmax
      refine (auto ih (k p) _ p hp.1).trans ⟨1, ?_⟩
      simp [show csucc g k p = x by
          refine csucc_eq hinj (hx.trans hp.1.symm) (Or.inl ⟨hp.2, fun f hf hpf => ?_⟩)
          by_contra hlt
          grind]
    · push Not at hlow
      have := auto hinj m x (hm.trans hx.symm)
      subst this
      exact Perm.SameCycle.refl _ _
  exact (key (k d) d rfl le_rfl).symm.trans (key (k e) e h.symm le_rfl)

end CSucc

/-! ## Chords of a page and the enclosure sets -/

/-- A chord `(u, v)` of a page on `N` spine vertices: `u + 2 ≤ v < N`, and not the spine edge
`(0, N - 1)`. -/
def ChordOK (N : ℕ) (c : ℕ × ℕ) : Prop := c.1 + 2 ≤ c.2 ∧ c.2 < N ∧ ¬ (c.1 = 0 ∧ c.2 + 1 = N)

/-- The chords of a page do not cross. -/
def NonCross (L : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ L, ∀ c' ∈ L, ¬ (c.1 < c'.1 ∧ c'.1 < c.2 ∧ c.2 < c'.2)

/-- The chords of the page enclosing the spine edge `(x, x + 1)` (none for the closing edge
`(N - 1, 0)`). -/
def Enc (N : ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : Finset (ℕ × ℕ) :=
  if x + 1 < N then L.toFinset.filter (fun c => c.1 ≤ x ∧ x + 1 ≤ c.2) else ∅

/-- The chords of the page enclosing the chord `c` (including `c`). -/
def Sup (L : List (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  L.toFinset.filter fun c' => c'.1 ≤ c.1 ∧ c.2 ≤ c'.2

/-- The chords of the page strictly enclosing the chord `c`. -/
def SSup (L : List (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) := (Sup L c).erase c

set_option hygiene false

local macro "have_hk" : tactic => `(tactic| (
    have hk := hOK _ hc
    simp only [ChordOK] at hk))

local macro "obtain_hN" : tactic => `(tactic| (
    obtain ⟨hN, -, -, hIok, hOok, hInc, hOnc⟩ := hV
    obtain ⟨hwok, hwt, hbr⟩ := hw))

local macro "rcases_c" : tactic => `(tactic| (
    rcases c with ⟨a, b⟩
    simp only [View.tail] at hwt
    subst hwt))

local macro "have_hk_2" : tactic => `(tactic| (
    have hk' := hIok _ hwok; simp only [ChordOK] at hk'; simp only [View.key] at hlt; omega))

local macro "intro_w_2" : tactic => `(tactic| (
    intro w' hw'
    have hk' := hIok _ hw'
    simp only [ChordOK] at hk'))

local macro "intro_w_3" : tactic => `(tactic| (
    intro w' hw'
    have hk' := hOok _ hw'
    simp only [ChordOK] at hk'))

local macro "rintro_hne" : tactic => `(tactic| (
    rintro ⟨hne, hp, h1⟩))

local macro "grind_ChordOK" : tactic => `(tactic| (
    grind [ChordOK, View.key, ViewOK]))

local macro "simp_key" : tactic => `(tactic| (
    simp only [View.key, View.tail] at hk ht; omega))

local macro "simp_key_2" : tactic => `(tactic| (
    simp only [View.key] at this; omega))

local macro "have_hk_3" : tactic => `(tactic| (
    have hk'' := hOok _ hw'
    simp only [ChordOK] at hk''
    have := hmin (.outP (a, w')) hw' rfl (by grind [View.key])))

local macro "have_hk_4" : tactic => `(tactic| (
    have hk := hOK _ hc
    have hk' := hOK _ hc'
    simp only [ChordOK] at hk hk'
    ext p
    rw [mem_SSup, mem_SSup]
    simp only
    constructor))

local macro "obtain_hN_2" : tactic => `(tactic| (
    obtain ⟨hN, -, -, hIok, hOok, -⟩ := hV))

local macro "simp_key_3" : tactic => `(tactic| (
    simp only [View.key, View.tail] at hk ht
    grind))

local macro "have_hmin" : tactic => `(tactic| (
    have := hmin (.outM (w', (x + 1) % B.N)) hw' rfl (by grind [View.key])
    grind [View.key]))

section Enclosure

variable {N : ℕ} {L : List (ℕ × ℕ)}

theorem mem_Sup {c p : ℕ × ℕ} : p ∈ Sup L c ↔ p ∈ L ∧ p.1 ≤ c.1 ∧ c.2 ≤ p.2 := by
  simp [Sup]

theorem mem_SSup {c p : ℕ × ℕ} : p ∈ SSup L c ↔ p ≠ c ∧ p ∈ L ∧ p.1 ≤ c.1 ∧ c.2 ≤ p.2 := by
  simp [SSup, Sup]

theorem mem_Enc {x : ℕ} {p : ℕ × ℕ} :
    p ∈ Enc N L x ↔ x + 1 < N ∧ p ∈ L ∧ p.1 ≤ x ∧ x + 1 ≤ p.2 := by
  unfold Enc
  split_ifs with h <;> simp [h]

variable (hNC : NonCross L) (hOK : ∀ c ∈ L, ChordOK N c)
include hNC hOK

theorem encA1 {x w : ℕ} (hc : (x, w) ∈ L) (hmin : ∀ w', (x, w') ∈ L → w ≤ w') :
    Enc N L x = Sup L (x, w) := by
  have_hk
  ext p
  rw [mem_Enc, mem_Sup]
  constructor
  · rintro ⟨-, hp, h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    rcases Nat.lt_or_ge p.1 x with hlt | hge
    · by_contra hlt2
      exact auto hNC _ hp _ hc
    grind
  grind

theorem encA2 {x w : ℕ} (hc : (w, x) ∈ L) (hno : ∀ w', (x, w') ∉ L)
    (hmin : ∀ w', (w', x) ∈ L → w ≤ w') : Enc N L x = SSup L (w, x) := by
  have_hk
  ext p
  rw [mem_Enc, mem_SSup]
  constructor
  · rintro ⟨hx, hp, h1⟩
    have hne : p.1 ≠ x := by grind
    have hle : p.1 ≤ w := by
      by_contra hlt
      exact auto hNC _ hc _ hp
    grind
  · rintro_hne
    have := (hOK _ hp).2.1
    grind

omit hNC hOK in
theorem encA3 (_hNC : NonCross L) (hOK : ∀ c ∈ L, ChordOK N c) {x : ℕ} (hx : x < N)
    (hno : ∀ p ∈ L, p.1 ≠ x ∧ p.2 ≠ x) :
    Enc N L x = Enc N L ((x + N - 1) % N) := by
  ext p
  rw [mem_Enc, mem_Enc]
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · have e : (0 + N - 1) % N = N - 1 := by rw [Nat.zero_add]; exact auto Nat.mod_eq_of_lt
    grind
  · rw [show (x + N - 1) % N = x - 1 by
        rw [show x + N - 1 = (x - 1) + N by omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt]]
    constructor
    · grind
    · rintro ⟨h0, hp, h1⟩
      have := (hOK p hp).2.1
      grind

theorem encB1 {u v w : ℕ} (hc : (u, v) ∈ L) (hc' : (w, v) ∈ L) (huw : u < w)
    (hmin : ∀ w', (w', v) ∈ L → u < w' → w ≤ w') : Sup L (u, v) = SSup L (w, v) := by
  have hk := hOK _ hc'
  simp only [ChordOK] at hk
  ext p
  rw [mem_Sup, mem_SSup]
  simp only
  constructor
  · grind
  · rintro ⟨hne, hp, h1, h2⟩
    refine ⟨hp, ?_, h2⟩
    by_contra hlt
    rcases Nat.lt_or_ge v p.2 with hv | hv
    · exact auto hNC _ hc _ hp
    grind

theorem encB2 {u v : ℕ} (hc : (u, v) ∈ L) (hno : ∀ w', (w', v) ∈ L → w' ≤ u) :
    Sup L (u, v) = Enc N L (v - 1) := by
  have_hk
  ext p
  rw [mem_Sup, mem_Enc]
  simp only
  constructor
  · grind
  · rintro ⟨-, hp, h1⟩
    refine ⟨hp, ?_, by omega⟩
    by_contra hlt
    rcases Nat.lt_or_ge v p.2 with hv | hv
    · exact auto hNC _ hc _ hp
    grind

theorem encC1 {u v w : ℕ} (hc : (u, v) ∈ L) (hc' : (u, w) ∈ L) (hvw : v < w)
    (hmin : ∀ w', (u, w') ∈ L → v < w' → w ≤ w') : SSup L (u, v) = Sup L (u, w) := by
  have_hk
  ext p
  rw [mem_SSup, mem_Sup]
  simp only
  constructor
  · rintro ⟨hne, hp, h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    rcases Nat.lt_or_ge p.1 u with hlt | hge
    · by_contra hlt2
      exact auto hNC _ hp _ hc'
    grind
  grind

theorem encC2 {u v w : ℕ} (hc : (u, v) ∈ L) (hc' : (w, u) ∈ L)
    (hno : ∀ w', (u, w') ∈ L → w' ≤ v) (hmin : ∀ w', (w', u) ∈ L → w ≤ w') :
    SSup L (u, v) = SSup L (w, u) := by
  have_hk_4
  · rintro_hne
    have hp1 : p.1 ≠ u := by grind
    have hle : p.1 ≤ w := by
      by_contra hlt
      exact auto hNC _ hc' _ hp
    grind
  · rintro_hne
    have hp2 : p.2 ≠ u := by grind
    have hge : v ≤ p.2 := by
      by_contra hlt
      exact auto hNC _ hp _ hc
    grind

theorem encC3 {u v : ℕ} (hc : (u, v) ∈ L) (hno : ∀ w', (u, w') ∈ L → w' ≤ v)
    (hno2 : ∀ w', (w', u) ∉ L) : SSup L (u, v) = Enc N L ((u + N - 1) % N) := by
  have_hk
  ext p
  rw [mem_SSup, mem_Enc]
  simp only
  rcases Nat.eq_zero_or_pos u with hu | hpos
  · have e : (u + N - 1) % N = N - 1 := by
      rw [hu, Nat.zero_add]; exact auto Nat.mod_eq_of_lt
    grind
  · rw [show (u + N - 1) % N = u - 1 by
        rw [show u + N - 1 = (u - 1) + N by omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt]]
    constructor
    · grind
    · rintro ⟨-, hp, h1⟩
      have hp2 : p.2 ≠ u := by grind
      have hge : v ≤ p.2 := by
        by_contra hlt
        exact auto hNC _ hp _ hc
      grind

theorem encD1 {x w : ℕ} (hx : x < N) (hc : (w, (x + 1) % N) ∈ L)
    (hmax : ∀ w', (w', (x + 1) % N) ∈ L → w' ≤ w) : Enc N L x = Sup L (w, (x + 1) % N) := by
  have_hk
  have hx1 : x + 1 < N := by
    by_contra h
    have : (x + 1) % N = 0 := by rw [show x + 1 = N by omega, Nat.mod_self]
    omega
  have e := Nat.mod_eq_of_lt hx1
  rw [e] at hc hmax ⊢
  ext p
  rw [mem_Enc, mem_Sup]
  simp only
  constructor
  · rintro ⟨-, hp, h1, h2⟩
    refine ⟨hp, ?_, h2⟩
    rcases Nat.lt_or_ge (x + 1) p.2 with hv | hv
    · by_contra hlt
      exact auto hNC _ hc _ hp
    grind
  grind

theorem encD2 {x w : ℕ} (hx : x < N) (hc : ((x + 1) % N, w) ∈ L)
    (hno : ∀ w', (w', (x + 1) % N) ∉ L) (hmax : ∀ w', ((x + 1) % N, w') ∈ L → w' ≤ w) :
    Enc N L x = SSup L ((x + 1) % N, w) := by
  have_hk
  ext p
  rw [mem_Enc, mem_SSup]
  simp only
  by_cases hx1 : x + 1 < N
  · rw [Nat.mod_eq_of_lt hx1] at hc hno hmax hk ⊢
    constructor
    · rintro ⟨-, hp, h1⟩
      have hp2 : p.2 ≠ x + 1 := by grind
      have hge : w ≤ p.2 := by
        by_contra hlt
        exact auto hNC _ hp _ hc
      grind
    grind
  · have e : (x + 1) % N = 0 := by rw [show x + 1 = N by omega, Nat.mod_self]
    grind

theorem encD3 {x : ℕ} (hx : x < N) (hno : ∀ p ∈ L, p.1 ≠ (x + 1) % N ∧ p.2 ≠ (x + 1) % N) :
    Enc N L x = Enc N L ((x + 1) % N) := by
  rw [encA3 hNC hOK (auto Nat.mod_lt) hno]
  congr 1
  rcases Nat.lt_or_ge (x + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h, show x + 1 + N - 1 = x + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  · rw [show x + 1 = N by omega, Nat.mod_self, zero_add, auto Nat.mod_eq_of_lt]
    omega

theorem encE1 {u v w : ℕ} (hc : (u, v) ∈ L) (hc' : (u, w) ∈ L) (hwv : w < v)
    (hmax : ∀ w', (u, w') ∈ L → w' < v → w' ≤ w) : Sup L (u, v) = SSup L (u, w) := by
  have hk := hOK _ hc'
  simp only [ChordOK] at hk
  ext p
  rw [mem_Sup, mem_SSup]
  simp only
  constructor
  · grind
  · rintro ⟨hne, hp, h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    by_contra hlt
    rcases Nat.lt_or_ge p.1 u with hl | hl
    · exact auto hNC _ hp _ hc
    grind

theorem encE2 {u v : ℕ} (hc : (u, v) ∈ L) (hno : ∀ w', (u, w') ∈ L → v ≤ w') :
    Sup L (u, v) = Enc N L u := by
  have_hk
  ext p
  rw [mem_Sup, mem_Enc]
  simp only
  constructor
  · grind
  · rintro ⟨-, hp, h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    by_contra hlt
    rcases Nat.lt_or_ge p.1 u with hl | hl
    · exact auto hNC _ hp _ hc
    grind

theorem encF1 {u v w : ℕ} (hc : (u, v) ∈ L) (hc' : (w, v) ∈ L) (hwu : w < u)
    (hmax : ∀ w', (w', v) ∈ L → w' < u → w' ≤ w) : SSup L (u, v) = Sup L (w, v) := by
  have_hk
  ext p
  rw [mem_SSup, mem_Sup]
  simp only
  constructor
  · rintro ⟨hne, hp, h1, h2⟩
    refine ⟨hp, ?_, h2⟩
    rcases Nat.lt_or_ge p.1 u with hl | hl
    · rcases Nat.lt_or_ge v p.2 with hv | hv
      · by_contra hlt
        exact auto hNC _ hc' _ hp
      grind
    · have hp2 : p.2 ≠ v := by grind
      exact auto absurd (hNC _ hc' _ hp)
  grind

theorem encF2 {u v w : ℕ} (hc : (u, v) ∈ L) (hc' : (v, w) ∈ L)
    (hno : ∀ w', (w', v) ∈ L → u ≤ w') (hmax : ∀ w', (v, w') ∈ L → w' ≤ w) :
    SSup L (u, v) = SSup L (v, w) := by
  have_hk_4
  · rintro_hne
    have hp2 : p.2 ≠ v := by grind
    have hge : w ≤ p.2 := by
      by_contra hlt
      exact auto hNC _ hp _ hc'
    grind
  · rintro_hne
    have hp1 : p.1 ≠ v := by grind
    have hle : p.1 ≤ u := by
      by_contra hlt
      exact auto hNC _ hc _ hp
    grind

theorem encF3 {u v : ℕ} (hc : (u, v) ∈ L) (hno : ∀ w', (w', v) ∈ L → u ≤ w')
    (hno2 : ∀ w', (v, w') ∉ L) : SSup L (u, v) = Enc N L v := by
  have_hk
  have hp2 : ∀ p ∈ L, p ≠ (u, v) → p.1 ≤ u → p.2 ≠ v := by grind
  ext p
  rw [mem_SSup, mem_Enc]
  simp only
  constructor
  · rintro_hne
    have := (hOK p hp).2.1
    grind
  · rintro ⟨-, hp, h1⟩
    have hp1 : p.1 ≠ v := by grind
    have hle : p.1 ≤ u := by
      by_contra hlt
      exact auto hNC _ hc _ hp
    grind

end Enclosure

/-! ## Darts of a book map -/

/-- A dart of a book map, by kind: forward and backward spine darts of the spine edge
`(x, x + 1 mod N)`, the two darts `(u → v)`, `(v → u)` of an inner chord `(u, v)`, of an outer
chord. -/
inductive View where
  | spF (x : ℕ)
  | spB (x : ℕ)
  | inP (c : ℕ × ℕ)
  | inM (c : ℕ × ℕ)
  | outP (c : ℕ × ℕ)
  | outM (c : ℕ × ℕ)
  deriving DecidableEq

namespace View

/-- The tail (vertex) of a dart. -/
def tail (N : ℕ) : View → ℕ
  | spF x => x
  | spB x => (x + 1) % N
  | inP c => c.1
  | inM c => c.2
  | outP c => c.1
  | outM c => c.2

/-- The head of a dart. -/
def head (N : ℕ) : View → ℕ
  | spF x => (x + 1) % N
  | spB x => x
  | inP c => c.2
  | inM c => c.1
  | outP c => c.2
  | outM c => c.1

/-- The key of a dart at its tail: forward spine `0`, inner chords by increasing offset of the
head (`2 … N - 2`), backward spine `N - 1`, outer chords by decreasing offset (`N … 2 N - 4`). -/
def key (N : ℕ) : View → ℕ
  | spF _ => 0
  | spB _ => N - 1
  | inP c => c.2 - c.1
  | inM c => N - c.2 + c.1
  | outP c => 2 * N - 2 - (c.2 - c.1)
  | outM c => N - 2 + c.2 - c.1

/-- The opposite dart. -/
def rev : View → View
  | spF x => spB x
  | spB x => spF x
  | inP c => inM c
  | inM c => inP c
  | outP c => outM c
  | outM c => outP c

theorem tail_rev (N : ℕ) (v : View) : tail N v.rev = head N v := by cases v <;> rfl

end View

/-- **Data of a two-page book map**: `N` spine vertices, the inner and the outer chords. -/
structure BookData where
  /-- The number of spine vertices. -/
  N : ℕ
  /-- The inner chords. -/
  I : List (ℕ × ℕ)
  /-- The outer chords. -/
  O : List (ℕ × ℕ)

namespace BookData

variable (B : BookData)

/-- Validity: at least three spine vertices, distinct well-formed chords, no crossing within a
page. -/
def Valid : Prop :=
  3 ≤ B.N ∧ B.I.Nodup ∧ B.O.Nodup ∧ (∀ c ∈ B.I, ChordOK B.N c) ∧ (∀ c ∈ B.O, ChordOK B.N c) ∧
    NonCross B.I ∧ NonCross B.O

/-- The number of edges. -/
def E : ℕ := B.N + B.I.length + B.O.length

/-- The dart `d` (edge `d / 2`, direction `d % 2`) by kind: spine edges `0 … N - 1`, then the
inner chords, then the outer chords. -/
def view (d : ℕ) : View :=
  if d / 2 < B.N then (if d % 2 = 0 then .spF (d / 2) else .spB (d / 2))
  else if d / 2 < B.N + B.I.length then
    (if d % 2 = 0 then .inP (B.I.getD (d / 2 - B.N) (0, 0))
      else .inM (B.I.getD (d / 2 - B.N) (0, 0)))
  else (if d % 2 = 0 then .outP (B.O.getD (d / 2 - B.N - B.I.length) (0, 0))
      else .outM (B.O.getD (d / 2 - B.N - B.I.length) (0, 0)))

/-- The darts that exist. -/
def ViewOK : View → Prop
  | .spF x => x < B.N
  | .spB x => x < B.N
  | .inP c => c ∈ B.I
  | .inM c => c ∈ B.I
  | .outP c => c ∈ B.O
  | .outM c => c ∈ B.O

/-- **The face label** of a dart: its page and the chords of that page enclosing the face on its
left. -/
def label : View → Bool × Finset (ℕ × ℕ)
  | .spF x => (false, Enc B.N B.O x)
  | .spB x => (true, Enc B.N B.I x)
  | .inP c => (true, Sup B.I c)
  | .inM c => (true, SSup B.I c)
  | .outP c => (false, SSup B.O c)
  | .outM c => (false, Sup B.O c)

/-- `w` is the next dart after key `k₀` at vertex `t`, cyclically. -/
def IsNext (t k₀ : ℕ) (w : View) : Prop :=
  B.ViewOK w ∧ View.tail B.N w = t ∧
    ((k₀ < View.key B.N w ∧ ∀ w', B.ViewOK w' → View.tail B.N w' = t → k₀ < View.key B.N w' →
        View.key B.N w ≤ View.key B.N w') ∨
      ((∀ w', B.ViewOK w' → View.tail B.N w' = t → View.key B.N w' ≤ k₀) ∧
        ∀ w', B.ViewOK w' → View.tail B.N w' = t → View.key B.N w ≤ View.key B.N w'))

theorem pred_mod_eq {N x : ℕ} (hx : x < N) (hx0 : 1 ≤ x) : (x + N - 1) % N = x - 1 := by
  rw [show x + N - 1 = (x - 1) + N by omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt]

theorem pred_mod_zero {N : ℕ} (hN : 1 ≤ N) : (0 + N - 1) % N = N - 1 := by
  rw [Nat.zero_add]; exact auto Nat.mod_eq_of_lt

/-- The backward spine dart into `x` from `x - 1` has tail... (the spine dart `(x - 1, x)`
reversed): its tail is `x`. -/
theorem tail_spB_pred {N x : ℕ} (hx : x < N) : ((x + N - 1) % N + 1) % N = x := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · rw [auto pred_mod_zero, auto Nat.sub_add_cancel, Nat.mod_self]
  · rw [pred_mod_eq hx hpos, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hx]

/-- A spine vertex whose successor is `x` is `x - 1 mod N`. -/
theorem eq_pred_of_succ {N x y : ℕ} (hy : y < N) (h : (y + 1) % N = x) : y = (x + N - 1) % N := by
  rcases Nat.lt_or_ge (y + 1) N with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at h
    subst h
    rw [show y + 1 + N - 1 = y + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · rw [show y + 1 = N by omega, Nat.mod_self] at h
    subst h
    rw [auto pred_mod_zero]
    omega

/-! ## Invariance of the face label -/

section Label

variable {B}

/-- Around a backward spine dart. -/
theorem label_next_spB (hV : B.Valid) {x : ℕ} (hx : x < B.N) {w : View}
    (hw : B.IsNext x 0 w) : B.label w = B.label (.spB x) := by
  obtain ⟨hN, -, -, hIok, hOok⟩ := hV
  obtain ⟨hwok, hwt, hbr⟩ := hw
  have hwit : B.ViewOK (.spB ((x + B.N - 1) % B.N)) := auto Nat.mod_lt
  have hwitt : View.tail B.N (.spB ((x + B.N - 1) % B.N)) = x := tail_spB_pred hx
  obtain ⟨hpos, hmin⟩ : 0 < View.key B.N w ∧ ∀ w', B.ViewOK w' → View.tail B.N w' = x →
      0 < View.key B.N w' → View.key B.N w ≤ View.key B.N w' := by
    grind [View.key]
  cases w with
  | spF y => grind [View.key]
  | spB y =>
    have hy := eq_pred_of_succ hwok hwt
    have hno : ∀ p ∈ B.I, p.1 ≠ x ∧ p.2 ≠ x := by
      intro p hp
      have hk := hIok p hp
      simp only [ChordOK] at hk
      constructor
      · intro h1
        have := hmin (.inP p) hp h1 (by grind [View.key])
        grind [View.key]
      · intro h2
        have := hmin (.inM p) hp h2 (by grind [View.key])
        grind [View.key]
    grind [label, encA3]
  | inP c =>
    rcases c with ⟨u, v⟩
    simp only [ViewOK] at hwok
    simp only [View.tail] at hwt
    subst hwt
    have hmin2 : ∀ w', (u, w') ∈ B.I → v ≤ w' := by
      intro w' hw'
      have hk := hIok _ hw'
      simp only [ChordOK] at hk
      have := hmin (.inP (u, w')) hw' rfl (by grind [View.key])
      grind [View.key]
    grind [label, encA1]
  | inM c =>
    rcases c with ⟨u, v⟩
    simp only [ViewOK] at hwok
    simp only [View.tail] at hwt
    subst hwt
    have hno : ∀ w', (v, w') ∉ B.I := by
      intro_w_2
      have := hmin (.inP (v, w')) hw' rfl (by grind [View.key])
      grind [View.key]
    have hmin2 : ∀ w', (w', v) ∈ B.I → u ≤ w' := by
      intro w' hw'
      have := hmin (.inM (w', v)) hw' rfl (by grind [View.key])
      grind [View.key]
    grind [label, encA2]
  | outP c =>
    grind_ChordOK
  | outM c =>
    grind_ChordOK

/-- Around the forward dart of an inner chord. -/
theorem label_next_inP (hV : B.Valid) {u v : ℕ} (hc : (u, v) ∈ B.I) {w : View}
    (hw : B.IsNext v (B.N - v + u) w) : B.label w = B.label (.inP (u, v)) := by
  obtain_hN
  have hk := hIok _ hc
  simp only [ChordOK] at hk
  have hwit : B.ViewOK (.spB ((v + B.N - 1) % B.N)) := auto Nat.mod_lt
  have hwitt : View.tail B.N (.spB ((v + B.N - 1) % B.N)) = v := tail_spB_pred hk.2.1
  obtain ⟨hpos, hmin⟩ : B.N - v + u < View.key B.N w ∧ ∀ w', B.ViewOK w' →
      View.tail B.N w' = v → B.N - v + u < View.key B.N w' →
        View.key B.N w ≤ View.key B.N w' := by
    grind [View.key]
  cases w with
  | spF y => grind [View.key]
  | spB y =>
    have hy := eq_pred_of_succ hwok hwt
    rw [auto pred_mod_eq hk.2.1] at hy
    have hno : ∀ w', (w', v) ∈ B.I → w' ≤ u := by
      intro_w_2
      by_contra hlt
      have := hmin (.inM (w', v)) hw' rfl (by grind [View.key])
      grind [View.key]
    grind [label, encB2]
  | inP c =>
    grind [ChordOK, View.key, ViewOK, View.tail]
  | inM c =>
    rcases_c
    simp only [View.key] at hpos
    simp only [label]
    rw [auto encB1 hInc hIok hc hwok _ (by
        intro w' hw' huw
        have := hmin (.inM (w', b)) hw' rfl (by grind [View.key])
        grind [View.key])]
  | outP c =>
    grind_ChordOK
  | outM c =>
    grind_ChordOK

/-- Around the backward dart of an inner chord. -/
theorem label_next_inM (hV : B.Valid) {u v : ℕ} (hc : (u, v) ∈ B.I) {w : View}
    (hw : B.IsNext u (v - u) w) : B.label w = B.label (.inM (u, v)) := by
  obtain_hN
  have hk := hIok _ hc
  simp only [ChordOK] at hk
  have hwit : B.ViewOK (.spB ((u + B.N - 1) % B.N)) := auto Nat.mod_lt
  have hwitt : View.tail B.N (.spB ((u + B.N - 1) % B.N)) = u := auto tail_spB_pred
  obtain ⟨hpos, hmin⟩ : v - u < View.key B.N w ∧ ∀ w', B.ViewOK w' →
      View.tail B.N w' = u → v - u < View.key B.N w' →
        View.key B.N w ≤ View.key B.N w' := by
    grind [View.key]
  cases w with
  | spF y => simp only [View.key] at hpos; omega
  | spB y =>
    simp only [label]
    rw [eq_pred_of_succ hwok hwt, encC3 hInc hIok hc (by
        intro_w_2
        by_contra hlt
        have := hmin (.inP (u, w')) hw' rfl (by grind [View.key])
        grind [View.key]) (by
        intro_w_2
        have := hmin (.inM (w', u)) hw' rfl (by grind [View.key])
        grind [View.key])]
  | inP c =>
    rcases_c
    simp only [View.key] at hpos
    simp only [label]
    rw [auto encC1 hInc hIok hc hwok _ (by
        intro w' hw' hvw
        have := hmin (.inP (a, w')) hw' rfl (by grind [View.key])
        grind [View.key])]
  | inM c =>
    rcases_c
    simp only [label]
    rw [encC2 hInc hIok hc hwok (by
        intro_w_2
        by_contra hlt
        have := hmin (.inP (b, w')) hw' rfl (by grind [View.key])
        grind [View.key]) (by
        intro w' hw'
        have := hmin (.inM (w', b)) hw' rfl (by grind [View.key])
        grind [View.key])]
  | outP c =>
    grind_ChordOK
  | outM c =>
    grind_ChordOK

/-- In the wrap-around case at a vertex `t`, the next dart is the forward spine dart. -/
theorem eq_spF_of_wrap (hV : B.Valid) {t : ℕ} (ht : t < B.N) {w : View} (hwok : B.ViewOK w)
    (hwt : View.tail B.N w = t)
    (hmin : ∀ w', B.ViewOK w' → View.tail B.N w' = t → View.key B.N w ≤ View.key B.N w') :
    w = .spF t := by
  obtain_hN_2
  have h0 := hmin (.spF t) ht rfl
  cases w with
  | spF y => simp only [View.tail] at hwt; grind
  | spB y => simp only [View.key] at h0; omega
  | inP c =>
    have hk := hIok _ hwok; simp only [ChordOK] at hk; simp only [View.key] at h0; omega
  | inM c =>
    have hk := hIok _ hwok; simp only [ChordOK] at hk; simp only [View.key] at h0; omega
  | outP c =>
    have hk := hOok _ hwok; simp only [ChordOK] at hk; simp only [View.key] at h0; omega
  | outM c =>
    have hk := hOok _ hwok; simp only [ChordOK] at hk; simp only [View.key] at h0; omega

/-- Around a forward spine dart. -/
theorem label_next_spF (hV : B.Valid) {x : ℕ} (hx : x < B.N) {w : View}
    (hw : B.IsNext ((x + 1) % B.N) (B.N - 1) w) : B.label w = B.label (.spF x) := by
  have hV' := hV
  obtain ⟨hN, -, -, hIok, hOok, hInc⟩ := hV
  obtain ⟨hwok, hwt, hbr⟩ := hw
  rcases hbr with ⟨hlt, hmin⟩ | ⟨hall, hmin⟩
  · cases w with
    | spF y => simp only [View.key] at hlt; omega
    | spB y => simp only [View.key] at hlt; omega
    | inP c =>
      have hk := hIok _ hwok; simp only [ChordOK] at hk; simp only [View.key] at hlt; omega
    | inM c =>
      have hk := hIok _ hwok; simp only [ChordOK] at hk; simp only [View.key] at hlt; omega
    | outM c =>
      rcases c with ⟨a, b⟩
      simp only [ViewOK] at hwok
      subst hwt
      have hmax : ∀ w', (w', (x + 1) % B.N) ∈ B.O → w' ≤ a := by
        intro_w_3
        have_hmin
      grind [encD1, label]
    | outP c =>
      rcases c with ⟨a, b⟩
      simp only [ViewOK] at hwok
      subst hwt
      have hk := hOok _ hwok
      simp only [ChordOK] at hk
      have hno : ∀ w', (w', (x + 1) % B.N) ∉ B.O := by
        intro_w_3
        have_hmin
      have hmax : ∀ w', ((x + 1) % B.N, w') ∈ B.O → w' ≤ b := by
        intro_w_3
        have := hmin (.outP ((x + 1) % B.N, w')) hw' rfl (by grind [View.key])
        grind [View.key]
      grind [label, encD2]
  · have hw := auto eq_spF_of_wrap hV' (auto Nat.mod_lt)
    subst hw
    have hno : ∀ p ∈ B.O, p.1 ≠ (x + 1) % B.N ∧ p.2 ≠ (x + 1) % B.N := by
      intro p hp
      have hk := hOok p hp
      simp only [ChordOK] at hk
      constructor
      · intro h1
        have := hall (.outP p) hp h1
        simp_key_2
      · intro h2
        have := hall (.outM p) hp h2
        simp_key_2
    grind [label, encD3]

/-- Around the backward dart of an outer chord. -/
theorem label_next_outM (hV : B.Valid) {u v : ℕ} (hc : (u, v) ∈ B.O) {w : View}
    (hw : B.IsNext u (2 * B.N - 2 - (v - u)) w) : B.label w = B.label (.outM (u, v)) := by
  have hV' := hV
  obtain_hN
  have hk := hOok _ hc
  simp only [ChordOK] at hk
  rcases hbr with ⟨hlt, hmin⟩ | ⟨hall, hmin⟩
  · cases w with
    | spF y => simp only [View.key] at hlt; omega
    | spB y => simp only [View.key] at hlt; omega
    | inP c =>
      have_hk_2
    | inM c =>
      have_hk_2
    | outM c =>
      grind [View.key, View.tail]
    | outP c =>
      rcases_c
      simp only [View.key] at hlt
      simp only [label]
      rw [encE1 hOnc hOok hc hwok (by omega) (by
          intro w' hw' hwv
          have_hk_3
          simp only [View.key] at this; omega)]
  · have hw := eq_spF_of_wrap hV' (by omega) hwok hwt hmin
    subst hw
    have hno : ∀ w', (u, w') ∈ B.O → v ≤ w' := by
      intro w' hw'
      by_contra hlt
      have := hall (.outP (u, w')) hw' rfl
      simp_key_2
    grind [label, encE2]

/-- Around the forward dart of an outer chord. -/
theorem label_next_outP (hV : B.Valid) {u v : ℕ} (hc : (u, v) ∈ B.O) {w : View}
    (hw : B.IsNext v (B.N - 2 + v - u) w) : B.label w = B.label (.outP (u, v)) := by
  have hV' := hV
  obtain_hN
  have hk := hOok _ hc
  simp only [ChordOK] at hk
  rcases hbr with ⟨hlt, hmin⟩ | ⟨hall, hmin⟩
  · cases w with
    | spF y => simp only [View.key] at hlt; omega
    | spB y => simp only [View.key] at hlt; omega
    | inP c =>
      have_hk_2
    | inM c =>
      have_hk_2
    | outM c =>
      rcases_c
      simp only [View.key] at hlt
      simp only [label]
      rw [encF1 hOnc hOok hc hwok (by omega) (by
          intro w' hw' hwu
          have hk'' := hOok _ hw'
          have := hmin (.outM (w', b)) hw' rfl (by grind [View.key])
          simp only [View.key] at this; omega)]
    | outP c =>
      rcases_c
      have hk' := hOok _ hwok
      simp only [ChordOK] at hk'
      simp only [label]
      rw [encF2 hOnc hOok hc hwok (by
          intro w' hw'
          have hk'' := hOok _ hw'
          by_contra hlt'
          have := hmin (.outM (w', a)) hw' rfl (by grind [View.key])
          grind [View.key]) (by
          intro w' hw'
          have_hk_3
          grind [View.key])]
  · have hw := eq_spF_of_wrap hV' (by omega) hwok hwt hmin
    subst hw
    have hno : ∀ w', (w', v) ∈ B.O → u ≤ w' := by
      intro w' hw'
      by_contra hlt
      have := hall (.outM (w', v)) hw' rfl
      simp_key_2
    have hno2 : ∀ w', (v, w') ∉ B.O := by
      intro_w_3
      have := hall (.outP (v, w')) hw' rfl
      simp_key_2
    grind [label, encF3]

/-- **The face label is invariant**: the dart following the reverse of `v` at the head of `v`
has the label of `v`. -/
theorem label_next (hV : B.Valid) {v : View} (hv : B.ViewOK v) {w : View}
    (hw : B.IsNext (View.head B.N v) (View.key B.N v.rev) w) : B.label w = B.label v := by
  cases v with
  | spF x => exact auto label_next_spF
  | spB x => exact auto label_next_spB
  | inP c => rcases c with ⟨u, v⟩; exact auto label_next_inP
  | inM c => rcases c with ⟨u, v⟩; exact auto label_next_inM
  | outP c => rcases c with ⟨u, v⟩; exact auto label_next_outP
  | outM c => rcases c with ⟨u, v⟩; exact auto label_next_outM

end Label

/-! ## Darts as numbers -/

theorem ite_t {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by grind

section Darts

variable {B}

theorem getD_mem {L : List (ℕ × ℕ)} {i : ℕ} (hi : i < L.length) : L.getD i (0, 0) ∈ L := by
  grind

/-- Every dart has a kind that exists. -/
theorem view_ok {d : ℕ} (hd : d < 2 * B.E) : B.ViewOK (B.view d) := by
  unfold view E at *
  grind [ViewOK]

/-- Every existing kind is a dart. -/
theorem exists_view {v : View} (hv : B.ViewOK v) : ∃ d, d < 2 * B.E ∧ B.view d = v := by
  unfold E
  cases v with
  | spF x =>
    refine ⟨2 * x, by simp only [ViewOK] at hv; omega, ?_⟩
    simp only [ViewOK] at hv
    grind [view]
  | spB x =>
    refine ⟨2 * x + 1, by simp only [ViewOK] at hv; omega, ?_⟩
    simp only [ViewOK] at hv
    grind [view]
  | inP c =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show c ∈ B.I from hv)
    refine ⟨2 * (B.N + i), by omega, ?_⟩
    grind [view]
  | inM c =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show c ∈ B.I from hv)
    refine ⟨2 * (B.N + i) + 1, by omega, ?_⟩
    grind [view]
  | outP c =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show c ∈ B.O from hv)
    refine ⟨2 * (B.N + B.I.length + i), by omega, ?_⟩
    grind [view]
  | outM c =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show c ∈ B.O from hv)
    refine ⟨2 * (B.N + B.I.length + i) + 1, by omega, ?_⟩
    grind [view]

/-- Distinct darts have distinct kinds. -/
theorem view_inj (hV : B.Valid) {d d' : ℕ} (hd : d < 2 * B.E) (hd' : d' < 2 * B.E)
    (h : B.view d = B.view d') : d = d' := by
  obtain ⟨-, hIn, hOn, -⟩ := hV
  unfold E at hd hd'
  unfold view at h
  grind

/-- The opposite dart as a number. -/
def oppN (d : ℕ) : ℕ := if d % 2 = 0 then d + 1 else d - 1

attribute [grind =] oppN

theorem oppN_lt {d : ℕ} (hd : d < 2 * B.E) : oppN d < 2 * B.E := by
  grind

theorem oppN_oppN (d : ℕ) : oppN (oppN d) = d := by
  grind

theorem oppN_ne (d : ℕ) : oppN d ≠ d := by
  grind

theorem view_oppN (d : ℕ) : B.view (oppN d) = (B.view d).rev := by
  grind [view, View.rev]

theorem tail_lt (hV : B.Valid) {v : View} (hv : B.ViewOK v) : View.tail B.N v < B.N := by
  obtain_hN_2
  cases v with
  | spF x => exact hv
  | spB x => exact auto Nat.mod_lt
  | inP c => have := (hIok _ hv).2.1; have := (hIok _ hv).1; grind [View.tail]
  | inM c => exact (hIok _ hv).2.1
  | outP c => have := (hOok _ hv).2.1; have := (hOok _ hv).1; grind [View.tail]
  | outM c => exact (hOok _ hv).2.1

/-- **Keys are injective at a vertex.** -/
theorem key_inj (hV : B.Valid) {v v' : View} (hv : B.ViewOK v) (hv' : B.ViewOK v')
    (ht : View.tail B.N v = View.tail B.N v') (hk : View.key B.N v = View.key B.N v') :
    v = v' := by
  obtain_hN_2
  cases v with
  | spF x =>
    cases v' with
    | spF y => simp only [View.tail] at ht; grind
    | spB y => simp only [View.key] at hk; omega
    | inP c => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | inM c => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outP c => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outM c => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
  | spB x =>
    cases v' with
    | spF y => simp only [View.key] at hk; omega
    | spB y =>
      simp only [ViewOK] at hv hv'
      simp only [View.tail] at ht
      have e1 := eq_pred_of_succ hv rfl
      have e2 := eq_pred_of_succ hv' rfl
      grind
    | inP c => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | inM c => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outP c => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outM c => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
  | inP c =>
    have h0 := hIok _ hv; simp only [ChordOK] at h0
    cases v' with
    | spF y => simp only [View.key] at hk; omega
    | spB y => simp only [View.key] at hk; omega
    | inP c' =>
      have := hIok _ hv'; simp only [ChordOK] at this
      simp_key_3
    | inM c' =>
      simp_key
    | outP c' => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outM c' => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
  | inM c =>
    have h0 := hIok _ hv; simp only [ChordOK] at h0
    cases v' with
    | spF y => simp only [View.key] at hk; omega
    | spB y => simp only [View.key] at hk; omega
    | inP c' =>
      have := hIok _ hv'; simp only [ChordOK] at this
      simp_key
    | inM c' =>
      simp_key_3
    | outP c' => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outM c' => have := hOok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
  | outP c =>
    have h0 := hOok _ hv; simp only [ChordOK] at h0
    cases v' with
    | spF y => simp only [View.key] at hk; omega
    | spB y => simp only [View.key] at hk; omega
    | inP c' => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | inM c' => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outP c' =>
      have := hOok _ hv'; simp only [ChordOK] at this
      simp_key_3
    | outM c' =>
      simp_key
  | outM c =>
    have h0 := hOok _ hv; simp only [ChordOK] at h0
    cases v' with
    | spF y => simp only [View.key] at hk; omega
    | spB y => simp only [View.key] at hk; omega
    | inP c' => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | inM c' => have := hIok _ hv'; simp only [ChordOK] at this; simp only [View.key] at hk; omega
    | outP c' =>
      have := hOok _ hv'; simp only [ChordOK] at this
      simp_key
    | outM c' =>
      simp_key_3

end Darts

/-! ## The map and its planarity -/

section Map

variable {B}

/-- The vertex of a dart (as a number). -/
def gN (d : Fin (2 * B.E)) : ℕ := View.tail B.N (B.view d)

/-- The key of a dart (as a number). -/
def kN (d : Fin (2 * B.E)) : ℕ := View.key B.N (B.view d)

theorem keyInj (hV : B.Valid) : KeyInj (gN) (kN (B := B)) := by
  grind [KeyInj, key_inj, kN, view_ok, view_inj, gN]

/-- The rotation of the book map. -/
noncomputable def rotP (hV : B.Valid) : Perm (Fin (2 * B.E)) := csuccPerm (keyInj hV)

/-- The opposite dart as a permutation. -/
def oppP : Perm (Fin (2 * B.E)) :=
  Function.Involutive.toPerm (fun d => ⟨oppN d, oppN_lt d.2⟩)
    fun d => Fin.ext (oppN_oppN d)

@[simp] theorem oppP_val (d : Fin (2 * B.E)) : ((oppP) d).1 = oppN d := rfl

/-- The face permutation `rot ∘ opp` of the book map. -/
noncomputable def fpermP (hV : B.Valid) : Perm (Fin (2 * B.E)) := rotP hV * oppP

/-- **The face label is invariant under the face permutation.** -/
theorem label_fperm (hV : B.Valid) (d : Fin (2 * B.E)) :
    B.label (B.view (fpermP hV d)) = B.label (B.view d) := by
  set e := oppP d with he
  have hev : B.view e = (B.view d).rev := by exact view_oppN d
  have hspec := csucc_spec (gN) (kN) e
  exact label_next hV (view_ok d.2) (by
      have hge : gN e = View.head B.N (B.view d) := by
        unfold gN; rw [hev, View.tail_rev]
      have hke : kN e = View.key B.N (B.view d).rev := by grind [kN]
      obtain ⟨hg, hs⟩ := hspec
      refine ⟨auto view_ok, by rwa [← hge], ?_⟩
      rw [← hke, ← hge]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨h1, fun w' hw' ht hk => ?_⟩
        obtain ⟨f, hf, hfv⟩ := exists_view hw'
        have := h2 ⟨f, hf⟩ (by unfold gN; rwa [hfv])
          (by unfold kN; rwa [hfv])
        unfold kN at this; rwa [hfv] at this
      · refine Or.inr ⟨fun w' hw' ht => ?_, fun w' hw' ht => ?_⟩
        · obtain ⟨f, hf, hfv⟩ := exists_view hw'
          have := h1 ⟨f, hf⟩ (by grind [gN])
          unfold kN at this; grind
        · obtain ⟨f, hf, hfv⟩ := exists_view hw'
          have := h2 ⟨f, hf⟩ (by grind [gN])
          unfold kN at this; rwa [hfv] at this)

/-- The label is constant on the cycles of the face permutation. -/
theorem label_sameCycle (hV : B.Valid) {a b : Fin (2 * B.E)} (h : (fpermP hV).SameCycle a b) :
    B.label (B.view a) = B.label (B.view b) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have key : ∀ n : ℕ, B.label (B.view ((fpermP hV ^ n) a)) = B.label (B.view a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, label_fperm, ih]
  grind

/-- The faces of the book map: the cycles of the face permutation. -/
abbrev FaceT (hV : B.Valid) : Type := Quotient (Perm.SameCycle.setoid (fpermP hV))

/-- **The book map.** -/
noncomputable def map (hV : B.Valid) :
    Separator.CombMap (Fin B.N) (FaceT hV) (Fin (2 * B.E)) where
  rot := rotP hV
  opp := oppP
  vert d := ⟨gN d, tail_lt hV (view_ok d.2)⟩
  face := Quotient.mk _
  opp_opp d := Fin.ext (oppN_oppN d)
  opp_ne d h := oppN_ne d.1 (congrArg Fin.val h)
  vert_rot d := Fin.ext (g_csucc (g := gN) d)
  sameCycle_of_vert d e h := csucc_sameCycle (keyInj hV) (congrArg Fin.val h)
  face_fperm d := Quotient.sound (show (fpermP hV).SameCycle (rotP hV (oppP d)) d from
    ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; rfl⟩)
  sameCycle_of_face _ _ h := Quotient.exact h
  vert_surj x := ⟨⟨2 * x.1, by unfold E; omega⟩, Fin.ext (by
    show View.tail B.N (B.view (2 * x.1)) = x.1
    unfold view
    rw [ite_t (by omega), ite_t (by omega)]
    simp only [View.tail]; omega)⟩
  face_surj := Quotient.mk_surjective

end Map

end BookData

namespace BookData

/-! ## Planarity -/

section Planar

variable {B : BookData}

noncomputable instance instFintypeFaceT (hV : B.Valid) : Fintype (FaceT hV) := Fintype.ofFinite _

noncomputable instance instDecEqFaceT (hV : B.Valid) : DecidableEq (FaceT hV) :=
  Classical.decEq _

theorem view_spF {s : ℕ} (hs : s < B.N) : B.view (2 * s) = .spF s := by
  grind [view]

theorem view_spB {s : ℕ} (hs : s < B.N) : B.view (2 * s + 1) = .spB s := by
  grind [view]

theorem two_mul_lt {s : ℕ} (hs : s < B.N) : 2 * s < 2 * B.E := by unfold E; omega

theorem two_mul_add_one_lt {s : ℕ} (hs : s < B.N) : 2 * s + 1 < 2 * B.E := by unfold E; omega

/-- **The book map is connected** (through the spine). -/
theorem connected (hV : B.Valid) : (B.map hV).Connected := by
  intro S hrot hopp d hd e
  have hN := hV.1
  -- a set closed under the rotation contains whole vertices
  have hvert : ∀ x ∈ S, ∀ y : Fin (2 * B.E), gN y = gN x → y ∈ S := by
    intro x hx y hy
    have hsc : (rotP hV).SameCycle x y := csucc_sameCycle (keyInj hV) hy.symm
    obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
    clear hsc hy
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hrot _ ih
  set t := gN d with ht
  have htN : t < B.N := tail_lt hV (view_ok d.2)
  have heN : gN e < B.N := tail_lt hV (view_ok e.2)
  refine (show ∀ j : ℕ, ∀ y : Fin (2 * B.E), gN y = (t + j) % B.N → y ∈ S by
      intro j
      induction j with
      | zero =>
        intro y hy
        refine hvert d hd y ?_
        rw [hy, Nat.add_zero, Nat.mod_eq_of_lt htN]
      | succ j ih =>
        intro y hy
        set s := (t + j) % B.N with hs
        have hsN : s < B.N := auto Nat.mod_lt
        have hF : (⟨2 * s, two_mul_lt hsN⟩ : Fin (2 * B.E)) ∈ S := ih _ (by grind [view_spF, View.tail, gN])
        refine hvert _ (hopp _ hF) y ?_
        rw [hy]
        show (t + (j + 1)) % B.N = View.tail B.N (B.view (oppN (2 * s)))
        rw [show oppN (2 * s) = 2 * s + 1 by unfold oppN; split_ifs <;> omega, view_spB hsN]
        grind [View.tail]) (gN e + B.N - t) e ?_
  rw [show t + (gN e + B.N - t) = gN e + B.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt heN]

/-- The face label, on faces. -/
noncomputable def labelQ (hV : B.Valid) : FaceT hV → Bool × Finset (ℕ × ℕ) :=
  Quotient.lift (fun d => B.label (B.view d)) fun _ _ h => label_sameCycle hV h

theorem Sup_inj {L : List (ℕ × ℕ)} {c c' : ℕ × ℕ} (hc : c ∈ L) (hc' : c' ∈ L)
    (h : Sup L c = Sup L c') : c = c' := by
  have h1 : c ∈ Sup L c' := h ▸ auto mem_Sup.2
  have h2 : c' ∈ Sup L c := h.symm ▸ auto mem_Sup.2
  grind [Sup]

theorem Sup_nonempty {L : List (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ L) : Sup L c ≠ ∅ := by
  intro h
  have : c ∈ Sup L c := auto mem_Sup.2
  grind

/-- **The book map has at least `|I| + |O| + 2` faces.** -/
theorem card_face_ge (hV : B.Valid) :
    B.I.length + B.O.length + 2 ≤ Fintype.card (FaceT hV) := by
  obtain ⟨hN, hIn, hOn, -⟩ := id hV
  -- the witness labels
  let f : Option (Fin B.I.length) ⊕ Option (Fin B.O.length) → Bool × Finset (ℕ × ℕ)
    | .inl none => (true, ∅)
    | .inl (some i) => (true, Sup B.I B.I[i])
    | .inr none => (false, ∅)
    | .inr (some j) => (false, Sup B.O B.O[j])
  have h1 := Finset.card_le_card_of_injOn f (show ∀ a ∈ Finset.univ,
      f a ∈ Finset.univ.image (labelQ hV) by
      intro a _
      rw [Finset.mem_image]
      rcases a with (_ | i) | (_ | j)
      · refine ⟨Quotient.mk _ ⟨2 * (B.N - 1) + 1, auto two_mul_add_one_lt⟩, Finset.mem_univ _,
          ?_⟩
        show B.label (B.view (2 * (B.N - 1) + 1)) = _
        rw [auto view_spB]
        simp only [label, Enc, f]
        grind
      · obtain ⟨d, hd, hdv⟩ := exists_view (v := .inP B.I[i]) (List.getElem_mem _)
        refine ⟨Quotient.mk _ ⟨d, hd⟩, Finset.mem_univ _, ?_⟩
        show B.label (B.view d) = _
        grind [label]
      · refine ⟨Quotient.mk _ ⟨2 * (B.N - 1), auto two_mul_lt⟩, Finset.mem_univ _, ?_⟩
        show B.label (B.view (2 * (B.N - 1))) = _
        rw [auto view_spF]
        simp only [label, Enc, f]
        grind
      · obtain ⟨d, hd, hdv⟩ := exists_view (v := .outM B.O[j]) (List.getElem_mem _)
        refine ⟨Quotient.mk _ ⟨d, hd⟩, Finset.mem_univ _, ?_⟩
        show B.label (B.view d) = _
        grind [label]) (by
      intro a _ b _ hab
      grind [Sup_nonempty, Sup_inj])
  have h2 := Finset.card_image_le (s := Finset.univ) (f := labelQ hV)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at h1 h2
  omega

/-- **Planarity of the two-page book map.** -/
theorem planar (hV : B.Valid) : (B.map hV).Planar := by
  rw [Separator.CombMap.planar_iff]
  refine ⟨connected hV, ?_⟩
  have hF := card_face_ge hV
  unfold Separator.CombMap.euler Separator.CombMap.numE
  simp only [Fintype.card_fin]
  grind [E]
