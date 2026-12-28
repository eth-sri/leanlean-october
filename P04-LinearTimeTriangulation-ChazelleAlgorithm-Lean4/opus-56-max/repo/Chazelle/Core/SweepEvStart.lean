module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks
public import Chazelle.Core.SweepEvKey

/-!
# The sweep (WP-D), stage 3: the invariant at the start (task D2)

`startTask`: when every chord of `F₂⁺` attached at the start key `K` (offset `Lst`, the copy of the
shared vertex on the `C₁` side) is a bracket, the label set `{V}` made of the region `V` of `S₂`
faced in the model of `C₂` just before the end of the right stretch satisfies the invariant of
the event loop at `K`.

Proof: a non-enclosed position `x` beyond `K`, reached through bracket keys only, faces the
region faced at a position `w` just before `K` (`evGL`: `w` is not enclosed, its offset being
below `Lst`, and every chord attached between `w` and `x` is a bracket: none before `K`, the
chords at `K` by hypothesis, the later ones by the hypothesis of `EvInv`).  That region is the
region faced just before `K`, whose label is `V` (`valid_start`).
-/

namespace Chazelle.Core.SweepEv

open Set WalkEmbed Sweep

@[expose] public section

/-- The right stretch is shorter than the walk of `C`. -/
theorem Lst_lt_n (J : Merge.Junction) : Lst J < J.whole.model.W.n := by
  have hn := cm_n J.whole
  have_hm
  have h1 := J.one_le_m₁
  have hL : Lst J = rlen J := rL1_add_rL2 J
  grind [rlen]

/-- The offset of the start key is `Lst`. -/
theorem oW_start (J : Merge.Junction) (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) :
    J.oW ((((gW J + Lst J) % J.whole.model.W.n : ℕ)) + 0) = (Lst J) := by
  have h := off_key (g := gW J) (auto corr_right0 J).hg (Lst_lt_n J) le_rfl one_pos
  grind [Merge.Junction.oW]

/-- **Task D2: the invariant at the start.** -/
theorem startTask : StartTask := by
  intro J Q S₂ hP hS₂ _hF hbrk V hV hW₂
  have hS₂a := hS₂.2.1
  have hS₂f := hS₂.1
  set n := J.whole.model.W.n with hndef
  set pK := (gW J + Lst J) % n with hpKdef
  have hpK : pK < n := Nat.mod_lt _ (by have := Lst_lt_n J; omega)
  have hoK : J.oW (pK + 0) = (Lst J) := oW_start J hP hS₂a hS₂f
  have hL0 := Lst_pos J
  intro_p_2
  obtain ⟨R, hR, hWR, q, u, hq, hu, hncq, hfq, h1, h2, hgap⟩ :=
    before_region_exists' hP hS₂a hS₂f hpK le_rfl one_pos (by grind) hL0
  rw [hoK] at h1 h2 hgap
  -- the position before the start is not enclosed
  have hRG := evGL hP hS₂a hS₂f hq hp hu ht hncq hnc (by linarith) (by
      rintro ⟨e, -, pa, pb, ta, tb, -, -, -, hLa, hlt, -⟩
      linarith) hEx (by
      intro e he q' s hA ha hb
      rcases lt_trichotomy (J.oW (q' + s)) (Lst J) with hlt | heq | hgt
      · obtain ⟨k0, k1⟩ := attach_key_mem hA
        exact absurd (by grind) (hgap _ ⟨e, he, q', s, hA, rfl⟩ k0 k1)
      · rw [← hoK] at heq
        obtain ⟨rfl, rfl⟩ := pos_eq_of_oW hP hS₂a hS₂f hA.1 hpK hA.2.1 hA.2.2.1 le_rfl one_pos heq
        grind
      grind) hR hG hfq hf
  subst hRG
  refine ⟨V, Or.inl rfl, hV, ?_⟩
  exact auto valid_start J hP hS₂a hS₂f (by have := Lst_pos J; exact_mod_cast this)
