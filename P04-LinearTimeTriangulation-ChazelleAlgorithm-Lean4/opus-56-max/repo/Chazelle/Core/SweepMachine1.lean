module

public import Chazelle.Auto
public import Chazelle.Core.SweepAnswer3
public import Chazelle.Core.SweepWalk

/-!
# The sweep (WP-D), part 17: the abstract machine, generic walk facts

The abstract machine of the sweep (design `design-merge-v2.md` §9) moves along the walk of a model
from key to key.  Its state is anchored at an event key `K` (a walk position `(pK, tK)`): the
region faced **just after** `K` (`AfterFaces`) carries the current label, and every non-cut
position up to the next cut faces that region.  This file proves the generic facts, for any good
model `M` and a base `g` of the offsets:

* `off_add_small`, `eq_of_off_small`: offsets along one walk edge;
* `after_region_exists`: some region is faced just after every key, and no cut lies just after it;
* `faces_after_gap`: a non-cut position after `K` with no cut in between faces the region faced
  just after `K`;
* `before_region_exists`, `faces_before_gap`: the same just before a key.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft freeIn regionsIn)
open WalkEmbed

namespace Sweep

variable {n g p : ℕ} {t s u x : ℝ}

/-- Offsets along one walk edge. -/
theorem off_add_small (_hg : g < n) (_hp : p < n) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hts : t + s < 1) :
    off n g (p + (t + s)) = off n g (p + t) + s := by
  unfold off
  have hgp : (g : ℝ) ≤ p ∨ (p : ℝ) + 1 ≤ g := by
    rcases le_or_gt g p with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  grind

/-- A key whose offset is slightly above that of `(p, t)` (on the same edge) is the key
`p + t + u`. -/
theorem eq_of_off_small (hg : g < n) (hp : p < n) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (htu : t + u < 1) (hx0 : 0 ≤ x) (hxn : x < n)
    (h : off n g x = off n g (p + t) + u) : x = p + t + u := by
  have hpn : (p : ℝ) + 1 ≤ n := by exact_mod_cast hp
  unfold off at h
  grind

variable {M : Model}

/-- **The region faced just after a key**, and a cut-free stretch after it. -/
theorem after_region_exists (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hg : g < M.W.n) (hp : p < M.W.n) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∃ δ > 0, t + δ ≤ 1 ∧ (∀ s ∈ Ioo 0 δ, ¬ M.IsCut F (p + (t + s))) ∧
      ∃ G ∈ M.regions F, AfterFaces M p t G := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_not_cut_after hM hF hfin (p + t))
  have hδ₀' : 0 < δ₀ := hδ₀
  set δ := min δ₀ (1 - t) with hδ
  have hδ2 : δ ≤ 1 - t := min_le_right _ _
  have hnc : ∀ s ∈ Ioo 0 δ, ¬ M.IsCut F (p + (t + s)) := by
    intro s hs
    have := hsub ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    rw [Set.mem_ofPred_eq, add_assoc] at this
    exact this
  refine ⟨δ, by grind, by linarith, hnc, ?_⟩
  obtain ⟨U, hU, hfU⟩ := auto hM.exists_faces_of_not_cut hF hfin hp
    (t := t + δ / 2) _ ((by grind))
  refine ⟨U, hU, δ, by grind, fun s hs0 hs1 hs2 => ?_⟩
  obtain ⟨U', hU', hfU'⟩ := auto hM.exists_faces_of_not_cut hF hfin hp (t := t + s)
  suffices U' = U by grind
  have hg0 : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  have key : ∀ a b : ℝ, 0 < a → a < b → b < δ → ∀ A B : Set Point, A ∈ M.regions F →
      B ∈ M.regions F → M.Faces p (t + a) A → M.Faces p (t + b) B → A = B := by
    intro a b ha hab hb A B hA hB hfA hfB
    refine same_region_of_gap hM hF hfin hg0 (by exact_mod_cast hg) hA hB hp hp (by grind)
      (by grind) ((by grind))
      (by grind) hfA hfB ?_ ?_
    · grind [off_add_small]
    · intro x hx hx0 hxn ⟨h1, h2⟩
      rw [off_add_small hg hp ht0 ha.le (by linarith)] at h1
      rw [off_add_small hg hp ht0 (by linarith) (by linarith)] at h2
      set u := off M.W.n g x - off M.W.n g (p + t) with hu
      have hxe := auto eq_of_off_small hg hp ht0 (u := u) (by linarith) (by linarith)
      exact auto hnc u
  rcases lt_trichotomy s (δ / 2) with h | h | h
  · grind
  · subst h; exact auto WalkAx.faces_unique
  grind
