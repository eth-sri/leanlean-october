module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreCounts
public import Chazelle.Core.FactsL23
public import Chazelle.Core.WalkEmbed

/-!
# WP-E, Lemma 3.2 part 6: pruning the candidates of an arc

The search for a chord from the arc `Aᵢ` to the arc `Aⱼ` of a region `R` narrows down the
candidate walk positions of `Aᵢ` with chords `aa'` of the host model shot from points `a` strictly
inside `Aᵢ`.  A candidate `x` is *good* if its own chord `xx'` ends on the closed arc `Aⱼ` and
passes the count test.  This file proves:

* `sideInArc_rot`: cyclic betweenness is invariant under rotation of the keys (`WalkEmbed.off`);
* `sideExits_mono`: the side counts only depend on the cut keys inside the key interval;
* `cyc_dom_open`, `cyc_dom_same`: the key intervals of `aa'` contain every cut key of the key
  intervals of `xx'` when `a'` is strictly inside `Aⱼ`, or when `a' = x'`;
* `prune`: **the pruning lemma** — if the shot chord `aa'` fails the count test and the good
  candidate `x` is neither `a` nor `a'`, then `x` is strictly on the side of `aa'` that contains
  the open arc `Aⱼ`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (ChordSystem sideInArc regionsIn TouchesIn sideKey_inj sideInArc_swap)
open WalkEmbed (off)

variable {n g a b x A B u A' B' x' a' k y w k' b' k₁ k₂ l₁ l₂ t ta tb ai bi aj bj ta' tx tx' : ℝ}
  {S : Set (Set Point)} {R c e ea ex : Set Point} {p pa pb pa' px px' : ℕ}

variable {M : Model}

/-! ## Cyclic order -/

/-- Cyclic betweenness is invariant under rotation. -/
theorem sideInArc_rot (_hg0 : 0 ≤ g) (_hgn : g < n) (ha0 : 0 ≤ a) (han : a < n)
    (hb0 : 0 ≤ b) (hbn : b < n) (hx0 : 0 ≤ x) (hxn : x < n) :
    sideInArc a b x ↔ sideInArc (off n g a) (off n g b) (off n g x) := by
  grind [sideInArc, off]

/-- The closed cyclic interval `[a, b]`. -/
def ClosedArc (a b x : ℝ) : Prop := sideInArc a b x ∨ x = a ∨ x = b

/-- Facts about an interval `(A, B)` (keys in `[0, n)`) containing the key `0`. -/
theorem cyc_zero (hA0 : 0 ≤ A) (hAB : A ≠ B) (hi : sideInArc A B 0) : 0 < B ∧ B < A := by
  unfold sideInArc at hi
  grind

section
variable (hBA : B < A)
include hBA

/-- Outside an interval `(A, B)` containing `0`. -/
theorem cyc_zero_out (h : ¬ sideInArc A B u) : B ≤ u ∧ u ≤ A := by
  unfold sideInArc at h
  grind

/-- On the closed interval `[A, B]` containing `0` inside. -/
theorem cyc_zero_closed (h : ClosedArc A B x) : A ≤ x ∨ x ≤ B := by
  unfold ClosedArc sideInArc at h
  grind

end

section
variable (hA0 : 0 ≤ A) (hAB : A ≠ B) (hi : sideInArc A B 0)
include hA0 hAB hi

/-- **Domination when `a'` is strictly inside `Aⱼ`** (keys rotated so that `a` is at `0`). -/
theorem cyc_dom_open
    (hjA : ¬ sideInArc A B A')
    (hjB : ¬ sideInArc A B B') (hj0 : ¬ sideInArc A' B' 0)
    (ha' : sideInArc A' B' a') (hx : ClosedArc A B x) (hx' : ClosedArc A' B' x') (hxx : x ≠ x')
    (hui : ¬ sideInArc A B u) (huj : ¬ sideInArc A' B' u) :
    (sideInArc x x' u → sideInArc 0 a' u) ∧ (sideInArc x' x u → sideInArc a' 0 u) := by
  grind [sideInArc, ClosedArc]

/-- **Domination when `a' = x'`** (keys rotated so that `a` is at `0`). -/
theorem cyc_dom_same
    (hx : ClosedArc A B x) (hxk : x ≠ k) (hk : ¬ sideInArc A B k) (hui : ¬ sideInArc A B u) :
    (sideInArc x k u → sideInArc 0 k u) ∧ (sideInArc k x u → sideInArc k 0 u) := by
  obtain ⟨hB0, hBA⟩ := auto cyc_zero
  have h7 := cyc_zero_closed hBA hx
  grind [sideInArc]

end

/-- A more thorough closing tactic for cyclic case analyses (nested disjunctions). -/
macro "cyc_close2" : tactic => `(tactic| (
  (try simp only [not_and_or, not_or, not_lt] at *) <;>
  (casesm* _ ∧ _, _ ∨ _) <;>
  first
  | linarith
  | (constructor! <;> linarith)
  | (left; constructor! <;> linarith) | (right; constructor! <;> linarith)
  | (left; linarith) | (right; linarith)
  | (right; left; linarith) | (right; right; linarith)
  | (left; left; linarith) | (left; right; linarith)
  | (right; left; constructor! <;> linarith) | (right; right; constructor! <;> linarith)
  | (left; left; constructor! <;> linarith) | (left; right; constructor! <;> linarith)))

/-- A closed interval avoiding two keys lies on one side of them. -/
theorem cyc_closed_side (hy : sideInArc a b y)
    (hw : ClosedArc a b w) (hk : ¬ sideInArc a b k) (hk' : ¬ sideInArc a b k') (hkk : k ≠ k')
    (hwk : w ≠ k) (hwk' : w ≠ k') :
    sideInArc k k' w ↔ sideInArc k k' y := by
  rcases hw with hw | rfl | rfl
  · grind [sideInArc]
  all_goals grind [sideInArc]

/-- Two cyclic intervals with a common interior key and distinct starts: the start of one is
inside the other. -/
theorem cyc_overlap (hab : a ≠ b) (hab' : a' ≠ b') (haa : a ≠ a')
    (hy : sideInArc a b y) (hy' : sideInArc a' b' y) : sideInArc a b a' ∨ sideInArc a' b' a := by
  grind [sideInArc]

/-- A key is strictly on one side when it avoids both ends. -/
theorem cyc_two (hkk : k ≠ k') (hx : x ≠ k) (hx' : x ≠ k') :
    sideInArc k k' x ∨ sideInArc k' k x := by
  grind [sideInArc]

/-! ## Side counts -/

/-- The count test of a candidate chord: at least two exit chords of `R` attached strictly on each
side. -/
def CountOK (M : Model) (S : Set (Set Point)) (R : Set Point) (k₁ k₂ : ℝ) : Prop :=
  2 ≤ (sideExits M S R k₁ k₂).ncard ∧ 2 ≤ (sideExits M S R k₂ k₁).ncard

/-- The side counts only depend on the cut keys inside the key interval. -/
theorem sideExits_mono
    (h : ∀ u, M.IsCut S u → sideInArc k₁ k₂ u → sideInArc l₁ l₂ u) :
    sideExits M S R k₁ k₂ ⊆ sideExits M S R l₁ l₂ := by
  rintro c ⟨hc, p, t, hat, hin⟩
  exact ⟨hc, p, t, hat, h _ ⟨c, hc.1, p, t, hat, rfl⟩ hin⟩

/-- Domination of the count test. -/
theorem countOK_mono (hfin : S.Finite)
    (h₁ : ∀ u, M.IsCut S u → sideInArc k₁ k₂ u → sideInArc l₁ l₂ u)
    (h₂ : ∀ u, M.IsCut S u → sideInArc k₂ k₁ u → sideInArc l₂ l₁ u)
    (hc : CountOK M S R k₁ k₂) : CountOK M S R l₁ l₂ := by
  have hf : ∀ a b : ℝ, (sideExits M S R a b).Finite := fun a b =>
    (hfin.subset (Merge.exitsIn_subset S R)).subset (sideExits_subset S R a b)
  exact ⟨hc.1.trans (ncard_le_ncard (sideExits_mono h₁) (hf _ _)),
    hc.2.trans (ncard_le_ncard (sideExits_mono h₂) (hf _ _))⟩

/-! ## The pruning lemma -/

/-- The key of an attachment is in `[0, n)`. -/
theorem key_range {W : Polygon} (hA : W.SideAttach c p t) :
    0 ≤ p + t ∧ p + t < W.n := by
  have hp : (p : ℝ) + 1 ≤ W.n := by exact_mod_cast hA.1
  exact_1_3

/-- Offsets are injective on `[0, n)`. -/
theorem off_inj (_hg0 : 0 ≤ g) (_hgn : g < n) (hx0 : 0 ≤ x) (hxn : x < n)
    (hy0 : 0 ≤ y) (hyn : y < n) (h : off n g x = off n g y) : x = y := by
  unfold off at h
  grind

/-- Rotation of a closed interval. -/
theorem closedArc_rot (hg0 : 0 ≤ g) (hgn : g < n) (ha0 : 0 ≤ a) (han : a < n)
    (hb0 : 0 ≤ b) (hbn : b < n) (hx0 : 0 ≤ x) (hxn : x < n) :
    ClosedArc a b x ↔ ClosedArc (off n g a) (off n g b) (off n g x) := by
  unfold ClosedArc
  grind [sideInArc_rot, off]

/-- An attachment of an admissible chord `e` attached at `A` and `A'` is `A` or `A'` (by key). -/
theorem attach_key_cases (hM : WalkAx M) (he : e ∈ M.Adm)
 (hA : M.W.SideAttach e pa ta) (hB : M.W.SideAttach e pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (h : M.W.SideAttach e p t) :
    p + t = pa + ta ∨ p + t = pb + tb := by
  obtain ⟨a, b, hab, heq, -, hopen, -⟩ := hM.ends e he
  rw [heq] at hA hB h
  have ha := hM.attach_endpoint hopen hA
  have hb := hM.attach_endpoint hopen hB
  have hx := hM.attach_endpoint hopen h
  rw [← heq] at hA hB h
  have key : ∀ q s, M.W.SideAttach e q s → M.W.sidePt p t = M.W.sidePt q s →
      p + t = q + s := by
    intro q s hq hpt
    obtain ⟨h1⟩ := attach_unique hM he h hq hpt
    grind
  grind

set_option hygiene false

local macro "obtain_hu0" : tactic => `(tactic| (
    obtain ⟨hu0, hun⟩ := WalkAx.cut_bounds hu
    have hdom := auto cyc_dom_same (on0 hai0) habo hi'
      ((crot hai0 hain hbi0 hbin hkx0 hkxn).1 hkx)
      (fun h => hxa' (auto oinj))
      _
      (by rw [← auto rot]; grind)
    grind))

/-- **The pruning lemma.**  Let `Aᵢ = (aᵢ, bᵢ)` and `Aⱼ = (aⱼ, bⱼ)` be two distinct arcs of the
region `R` of the nonempty family `S`.  Let the admissible chord `e_a` be attached at `A`, with key
strictly inside `Aᵢ`, and at `A'`, and fail the count test; let the admissible chord `e_x` be
attached at `X`, with key in the closed arc `Aᵢ`, and at `X'`, with key in the closed arc `Aⱼ`, and
pass the count test.  If the key of `X` is neither that of `A` nor that of `A'`, then `A'` is not
inside `Aⱼ`, and the key of `X` is strictly on the side of `e_a` that contains the open arc
`Aⱼ`. -/
theorem prune (hM : WalkAx M) (hfin : S.Finite)
    (hne : S.Nonempty) (hAi : M.IsArc S R ai bi)
    (hAj : M.IsArc S R aj bj) (hij : ai ≠ aj)
 (hea : ea ∈ M.Adm)
    (hA : M.W.SideAttach ea pa ta) (hA' : M.W.SideAttach ea pa' ta')
    (hAA' : M.W.sidePt pa ta ≠ M.W.sidePt pa' ta') (hka : sideInArc ai bi (pa + ta))
 (hex : ex ∈ M.Adm)
    (hX : M.W.SideAttach ex px tx) (hX' : M.W.SideAttach ex px' tx')
    (hXX' : M.W.sidePt px tx ≠ M.W.sidePt px' tx') (hkx : ClosedArc ai bi (px + tx))
    (hkx' : ClosedArc aj bj (px' + tx'))
    (hgood : CountOK M S R (px + tx) (px' + tx')) (hbad : ¬ CountOK M S R (pa + ta) (pa' + ta'))
    (hxa : px + tx ≠ pa + ta) (hxa' : px + tx ≠ pa' + ta') :
    ¬ sideInArc aj bj (pa' + ta') ∧ ∀ y, sideInArc aj bj y →
      (sideInArc (pa + ta) (pa' + ta') (px + tx) ↔ sideInArc (pa + ta) (pa' + ta') y) := by
  set n := (M.W.n : ℝ) with hn
  set ka := pa + ta with hkad
  set ka' := pa' + ta' with hka'd
  set kx := px + tx with hkxd
  set kx' := px' + tx' with hkx'd
  obtain ⟨hka0, hkan⟩ := key_range hA
  obtain ⟨hka'0, hka'n⟩ := key_range hA'
  obtain ⟨hkx0, hkxn⟩ := key_range hX
  obtain ⟨hkx'0, hkx'n⟩ := key_range hX'
  obtain ⟨hcai, hcbi, hab⟩ := WalkAx.arc_cuts hne hAi
  obtain ⟨hcaj⟩ := WalkAx.arc_cuts hne hAj
  obtain ⟨hai0, hain, hbi0, hbin, -, hnoi, -⟩ := hAi
  obtain ⟨haj0, hajn, hbj0, hbjn, -, hnoj, -⟩ := hAj
  have hkk : ka ≠ ka' := key_ne_of_attach hA hA' hAA'
  have hxx : kx ≠ kx' := key_ne_of_attach hX hX' hXX'
  -- the two open arcs are disjoint
  have hF1'' : ¬ sideInArc aj bj ai := by grind
  have disj : ∀ z, sideInArc ai bi z → ¬ sideInArc aj bj z := by
    grind [cyc_overlap]
  have hF4 : ¬ sideInArc ai bi kx' := by
    grind [ClosedArc]
  -- rotation by `ka`
  have rot := fun {a b x : ℝ} ha0 (han : a < n) hb0 (hbn : b < n)
      hx0 (hxn : x < n) =>
    sideInArc_rot (n := n) (g := ka) hka0 hkan ha0 han hb0 hbn hx0 hxn
  have crot := fun {a b x : ℝ} ha0 (han : a < n) hb0 (hbn : b < n)
      hx0 (hxn : x < n) =>
    closedArc_rot (n := n) (g := ka) hka0 hkan ha0 han hb0 hbn hx0 hxn
  have o0 := WalkEmbed.off_self n ka
  have on0 : ∀ {x}, 0 ≤ x → 0 ≤ off n ka x := fun h => WalkEmbed.off_nonneg h hkan
  have onn : ∀ {x}, x < n → off n ka x < n := fun h => WalkEmbed.off_lt h hka0
  have oinj : ∀ {x y}, 0 ≤ x → x < n → 0 ≤ y → y < n → off n ka x = off n ka y → x = y :=
    (off_inj hka0 hkan)
  have hi' : sideInArc (off n ka ai) (off n ka bi) 0 := by
    rw [← o0]; exact (rot hai0 hain hbi0 hbin hka0 hkan).1 hka
  have habo : off n ka ai ≠ off n ka bi := fun h => hab (auto oinj)
  -- (a) `a'` is not inside `Aⱼ`
  have ha'j : ¬ sideInArc aj bj ka' := by
    intro ha'
    apply hbad
    refine countOK_mono hfin (fun u hu h => ?_) (fun u hu h => ?_) hgood
    · obtain ⟨hu0, hun⟩ := WalkAx.cut_bounds hu
      have hdom := auto cyc_dom_open (on0 hai0) habo hi'
        _
        _
        (by rw [← o0, ← auto rot]; exact disj _ hka)
        ((rot haj0 hajn hbj0 hbjn hka'0 hka'n).1 ha') ((crot hai0 hain hbi0 hbin hkx0 hkxn).1 hkx)
        ((crot haj0 hajn hbj0 hbjn hkx'0 hkx'n).1 hkx')
        (fun h => hxx (auto oinj))
        (by rw [← auto rot]; grind)
      grind
    · obtain ⟨hu0, hun⟩ := WalkAx.cut_bounds hu
      have hdom := auto cyc_dom_open (on0 hai0) habo hi'
        _
        _
        _
        ((rot haj0 hajn hbj0 hbjn hka'0 hka'n).1 ha') ((crot hai0 hain hbi0 hbin hkx0 hkxn).1 hkx)
        ((crot haj0 hajn hbj0 hbjn hkx'0 hkx'n).1 hkx')
        (fun h => hxx (auto oinj))
        (by rw [← auto rot]; grind)
      grind
  -- (b) `x'` is not `a'`
  have hx'a' : kx' ≠ ka' := by
    intro heq
    apply hbad
    refine countOK_mono hfin (fun u hu h => ?_) (fun u hu h => ?_) hgood
    · obtain_hu0
    · obtain_hu0
  refine ⟨ha'j, fun y hy => ?_⟩
  -- (c) `x'`, hence `x`, is on the side of the open arc `Aⱼ`
  have hx'ka : kx' ≠ ka := by grind
  have hside := auto cyc_closed_side hy hkx' (disj _ hka)
  have hne' : ex ≠ ea := by
    intro h
    rw [h] at hX
    rcases attach_key_cases hM hea hA hA' hAA' hX with h | h
    all_goals grind
  rcases cyc_two hkk hx'ka hx'a' with h | h
  · have h1 := same_side hM hea hex hne' hA hA' hAA' hX' hX h
    rcases cyc_two hkk hxa hxa' with h2 | h2
    all_goals grind
  · have h1 := same_side hM hea hex hne' hA' hA hAA'.symm hX' hX h
    rcases cyc_two hkk hxa hxa' with h2 | h2
    · grind
    · constructor
      · grind
      · intro h3
        exfalso
        exact (sideInArc_swap hkk hx'ka hx'a').1 (hside.2 h3) h
