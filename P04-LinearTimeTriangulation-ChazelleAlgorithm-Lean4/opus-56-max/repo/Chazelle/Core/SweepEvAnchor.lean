module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTie

/-!
# The sweep (WP-D), stage 3: the invariant after a key with an anchored chord

At a key `K` of the `C₁` part carrying an **anchored** chord `Z` (attached also at a position of the
open right stretch), the event loop sets its label set to the side labels of the anchored chords at
`K` (`EvSideLab`).  `evInv_anchor` shows that this re-establishes `EvInv`: every later non-cut
position reached through keys carrying only bracket chords is enclosed, or faces a region on a side
of an anchored chord at `K`.  The proof follows the region just after `K`, through a bracket that
opens at `K` (then the region beyond its closer is the middle region of the tie at `K`, on a side of
`Z`), using `evGL`, `keyStruct`, `side_comp_off`, `faced_both_off` and, for ties, the pieces of a
chord of `S₂` (`pieces_le_two`).

Hypothesis `NoTieV` (a tie at a copy of the shared vertex beyond the start) is proved separately.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc)
open WalkEmbed

namespace Sweep

section Anchor

variable {S₂ : Set (Set Point)} {p p' pa pb pK pz q q' : ℕ}
  {t t' ε d d' ta tb tK tz oB oy ox s s' : ℝ} {G e Z c : Set Point}

variable (J : Merge.Junction)

/-- **Side labels**: every region on a side of `Z` has a valid label set `Λ`. -/
def EvSideLab (S₂ : Set (Set Point)) (Λ : Set (Set Point)) (Z : Set Point) : Prop :=
  ∀ G ∈ J.whole.model.regions (J.F₂plus S₂), ∀ ρ, (ρ = 1 ∨ ρ = -1) →
    J.whole.model.SideOf ρ Z G → EvVal J S₂ Λ G

/-- **No tie at a copy of the shared vertex beyond the start.** -/
def NoTieV (S₂ : Set (Set Point)) : Prop :=
  ∀ e ∈ J.F₂plus S₂, ∀ e' ∈ J.F₂plus S₂, e ≠ e' → ∀ p t,
    J.whole.model.W.SideAttach e p t → J.whole.model.W.SideAttach e' p t →
    J.whole.model.W.sidePt p t = J.shared → (Lst J) < J.oW (p + t) → False

variable {J}

section
variable (hP : J.P.Simple)
include hP

/-- Two positions with equal offsets are equal. -/
theorem pos_eq_of_oW
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hp : p < J.whole.model.W.n) (hp' : p' < J.whole.model.W.n) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (ht0' : 0 ≤ t') (ht1' : t' < 1) (h : J.oW (p + t) = J.oW (p' + t')) :
    p = p' ∧ t = t' := by
  obtain ⟨a0, a1⟩ := Corr.key_mem hp ht0 ht1
  obtain ⟨b0, b1⟩ := Corr.key_mem hp' ht0' ht1'
  exact Chazelle.Chain.sideKey_inj ht0 ht1 ht0' ht1' (off_inj (Nat.cast_nonneg _) (by
      exact_mod_cast (auto corr_right0 J).hg) a0 a1 b0 b1 h)

/-- **A cut-free stretch just after a position, of length below `ε`.** -/
theorem after_pos_eps
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hW : AfterFaces J.whole.model p t G) (hε : 0 < ε) :
    ∃ s, 0 < s ∧ s < ε ∧ t + s < 1 ∧ J.whole.model.Faces p (t + s) G ∧
      ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + (t + s)) ∧
      J.oW (p + (t + s)) = J.oW (p + t) + s ∧
      ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x → x < J.whole.model.W.n →
        ¬ (J.oW (p + t) < J.oW x ∧ J.oW x < J.oW (p + (t + s))) := by
  obtain ⟨δ, hδ, hW'⟩ := hW
  obtain ⟨s, hs0, hs1, hf, hnc, hoff, hgap⟩ := after_pos_exists hP hS₂ hS₂f hp ht0 ht1
    (G := G) ⟨min δ ε, lt_min hδ hε, by grind⟩
  -- shrink to below `ε`: the positions of the stretch face the same region
  by_cases hsε : s < ε
  · grind
  · push Not at hsε
    set s' := min (min δ ε) s / 2 with hs'
    have h1 := min_le_left (min δ ε) s
    have h2 := min_le_right (min δ ε) s
    have h4 := min_le_right δ ε
    have hs'0 : 0 < s' := by grind
    have hoff' : J.oW (p + (t + s')) = J.oW (p + t) + s' :=
      off_add_small (auto corr_right0 J).hg hp ht0 hs'0.le (by linarith)
    refine ⟨s', hs'0, by linarith, by linarith, by grind, ?_,
      hoff', ?_⟩
    · intro hcut
      obtain ⟨k0⟩ := auto Corr.key_mem hp (show 0 ≤ t + s' by linarith)
      grind
    grind

/-- **The direction of a chord at a position is unique.** -/
theorem dirAt_unique (he : e ∈ J.whole.augChords)
    (h : DirAt J.whole.model.W e p t d) (h' : DirAt J.whole.model.W e p t d') :
    d = d' := by
  obtain ⟨a, b, hab, heab, hy, -⟩ := (FactsChain.walkAx J.whole hP).ends e he
  have ha : a ∈ e := by rw [heab]; exact Geometry.left_mem_segment _ _
  have hb : b ∈ e := by rw [heab]; exact Geometry.right_mem_segment _ _
  grind [DirAt]

/-- **A chord leaves its two attachments in opposite directions.** -/
theorem dirAt_other (he : e ∈ J.whole.augChords)
 (hA : J.whole.model.W.SideAttach e pa ta)
    (hB : J.whole.model.W.SideAttach e pb tb)
    (hAB : J.whole.model.W.sidePt pa ta ≠ J.whole.model.W.sidePt pb tb)
    (h : DirAt J.whole.model.W e pa ta d) : DirAt J.whole.model.W e pb tb (-d) := by
  have hM := FactsChain.walkAx J.whole hP
  have hy :=
    (attach_snd_eq hP he hB hA.2.2.2.1)
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr ⟨by norm_num, dir_opposite hM he hA hB hAB h⟩
  · rcases hM.attach_dir he hB with h' | h'
    · grind [DirAt]
    · exfalso
      have e1 := h' _ hA.2.2.2.1
      have e2 := h _ hB.2.2.2.1
      grind

/-- **The anchored chord is not strictly inside a bracket interval**: a chord `e ≠ Z` attached at
offsets `A < B` with `A < oK < B`, `Z` attached at `K` and at an offset below `A`, is impossible. -/
theorem anchor_not_inside
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hZ : Z ∈ J.F₂plus S₂) (he : e ∈ J.F₂plus S₂) (hZe : Z ≠ e)
 (hZK : J.whole.model.W.SideAttach Z pK tK)
    (hZz : J.whole.model.W.SideAttach Z pz tz)
    (hA : J.whole.model.W.SideAttach e pa ta) (hB : J.whole.model.W.SideAttach e pb tb)
    (h1 : J.oW (pa + ta) < J.oW (pK + tK)) (h2 : J.oW (pK + tK) < J.oW (pb + tb))
    (hz : J.oW (pz + tz) < J.oW (pa + ta)) : False := by
  have hC := auto corr_right0 J
  have_hg0
  have := no_cross_off hC.hM hC.hF hC.hfin he hZ (Ne.symm hZe) hA hB (pt_ne_of_off_ne hP hS₂ hS₂f he hA hB (by linarith : J.oW (pa + ta) ≠ J.oW (pb + tb))) hZK hZz hg0 (by exact_mod_cast hC.hg)
    (by rw [← oW_eq, ← oW_eq]; linarith) (by rw [← oW_eq, ← oW_eq]; omega)
    (by rw [← oW_eq, ← oW_eq]; omega)
  rw [← oW_eq, ← oW_eq, ← oW_eq] at this
  grind

/-- **A position just after a key with a closed block before it is not enclosed**: if the chords
attached at offsets in `[oK, oB]` other than `Z` have all their attachments there, `Z` is attached
at `K` and below `Lst`, and the position `y` (just after `B`, no cut between) precedes a
non-enclosed `x`, then `y` is not enclosed. -/
theorem noEncl_of_closed
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hZ : Z ∈ J.F₂plus S₂)
    (hZK : J.whole.model.W.SideAttach Z pK tK)
    (hZz : J.whole.model.W.SideAttach Z pz tz) (hzL : J.oW (pz + tz) < Lst J)
    (hLst : (Lst J) ≤ J.oW (pK + tK)) (hKB : J.oW (pK + tK) ≤ oB)
    (hcl : ∀ e ∈ J.F₂plus S₂, e ≠ Z → ∀ q s, J.whole.model.W.SideAttach e q s →
      J.oW (pK + tK) ≤ J.oW (q + s) → J.oW (q + s) ≤ oB → ∀ q' s',
        J.whole.model.W.SideAttach e q' s' →
          J.oW (pK + tK) ≤ J.oW (q' + s') ∧ J.oW (q' + s') ≤ oB)
 (hBy : oB < oy) (hyx : oy < ox) (hgap : ∀ e ∈ J.F₂plus S₂, ∀ q s,
      J.whole.model.W.SideAttach e q s → ¬ (oB < J.oW (q + s) ∧ J.oW (q + s) < oy))
    (hEx : ¬ EvEncl J S₂ ox) : ¬ EvEncl J S₂ oy := by
  rintro ⟨e, he, qa, qb, sa, sb, hA, hB, hAB, hLa, hay, hby⟩
  -- the first attachment is at most `oB`
  have hA' : J.oW (qa + sa) ≤ oB := by
    grind
  rcases hby with hby | hby
  · -- a bracket: the other end beyond `x` would enclose `x`
    have hbx : J.oW (qb + sb) ≤ ox := by
      by_contra h
      push Not at h
      exact hEx ⟨e, he, qa, qb, sa, sb, hA, hB, hAB, hLa, by linarith, Or.inl h⟩
    by_cases heZ : e = Z
    · subst heZ
      -- `Z` has an attachment below `Lst`: it is `qa` or `qb`
      have hC := auto corr_right0 J
      rcases key_of_two hC.hM (hC.hF he) hA hB hAB hZz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals grind
    grind [anchor_not_inside]
  · -- a pocket: `x` is enclosed too
    exact hEx ⟨e, he, qa, qb, sa, sb, hA, hB, hAB, hLa, by linarith, Or.inr hby⟩

/-- **A chord nested in another**: a chord `e ≠ c` attached strictly between the two attachments
of `c` has all its attachments between them. -/
theorem closed_nested
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hc : c ∈ J.F₂plus S₂) (he : e ∈ J.F₂plus S₂) (hce : c ≠ e)
 (hA : J.whole.model.W.SideAttach c pa ta)
    (hB : J.whole.model.W.SideAttach c pb tb) (hab : J.oW (pa + ta) < J.oW (pb + tb))
    (hQ : J.whole.model.W.SideAttach e q s) (h1 : J.oW (pa + ta) < J.oW (q + s))
    (h2 : J.oW (q + s) < J.oW (pb + tb)) (hQ' : J.whole.model.W.SideAttach e q' s') :
    J.oW (pa + ta) ≤ J.oW (q' + s') ∧ J.oW (q' + s') ≤ J.oW (pb + tb) := by
  have hC := auto corr_right0 J
  have_hg0
  have := no_cross_off hC.hM hC.hF hC.hfin hc he hce hA hB (pt_ne_of_off_ne hP hS₂ hS₂f hc hA hB hab.ne) hQ hQ' hg0 (by exact_mod_cast hC.hg)
    (by rw [← oW_eq, ← oW_eq]; omega) (by rw [← oW_eq, ← oW_eq]; omega)
    (by rw [← oW_eq, ← oW_eq]; omega)
  rw [← oW_eq, ← oW_eq, ← oW_eq] at this
  omega

end

/-- The keys of the attachments of a chord. -/
theorem attach_key_mem
    (hA : J.whole.model.W.SideAttach e q s) :
    0 ≤ q + s ∧ q + s < J.whole.model.W.n :=
  Corr.key_mem hA.1 hA.2.1 hA.2.2.1
