module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepChain

/-!
# The sweep (WP-D), part 9: chain brackets (events in unlabelled regions)

A region `G` of `F₂⁺` without a label (`∀ V, ¬ RLabel J S₂ G V`) that lies on the side `ρ` of a
fused chord `e ⊆ c ∈ S₂` attached in the right stretch is the middle region of a *chain*: the
collinear chords of `F₂⁺` through ties at `C₂` vertices, all with `G` on their side `ρ` and all
contained in chords of `S₂` with the same region `V` of `S₂` on their side `ρ` (`local_step`).
The chain leaves the right stretch at its two ends `Z₂`, `Z₁`, and it acts as a *bracket*: the
positions of the `C₁` part faced by `G` lie between `Z₂` and `Z₁`, and no chord of `F₂⁺` with an
attachment in `[0, L]` (offsets from the base of the right stretch) is attached strictly between
them, except at the shared vertex.  So the first such cut after a position faced by `G` is the
end `Z₁` of the chain, made by a chord whose chord of `S₂` has `V` on the side of `G`: the sweep
finds it among the pieces of the exit chords of its label `V`.

* `side_arc`: walk order in offsets (`sideInArc_rev_iff_off`, `no_cross_off` are in
  `SweepLabelGap`).
* `chain_gen`: the walk along a chain with an invariant propagated across ties.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

variable {M : Model} {F S₂ : Set (Set Point)} {f G c c' e h : Set Point}
  {pn pf p pa pb ph pz p₀ : ℕ} {tn tf ρ θ t ta tb th tz t₀ : ℝ} {Q : Polygon}

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm)
include hM hF

/-- **The side of a chord confines the positions facing it** (the core of `chord_bound`): if `G`
is on the side `ρ` of `f`, attached at `N` and `Fr`, with orientation `θ`, then no position
facing `G` lies in the cyclic interval from `Fr` to `N` (`θ = 1`) or from `N` to `Fr`
(`θ = -1`). -/
theorem side_arc
    (hf : f ∈ F) (hN : M.W.SideAttach f pn tn)
    (hFr : M.W.SideAttach f pf tf) (hNF : M.W.sidePt pn tn ≠ M.W.sidePt pf tf)
    (hρ : ρ = 1 ∨ ρ = -1) (hG : G ∈ M.regions F) (hS : M.SideOf ρ f G)
 (hori : 0 < θ * ρ * ((M.W.sidePt pn tn).1 - (M.W.sidePt pf tf).1))
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hfG : M.Faces p t G) :
    (θ = 1 → ¬ sideInArc (pf + tf) (pn + tn) (p + t)) ∧
      (θ = -1 → ¬ sideInArc (pn + tn) (pf + tf) (p + t)) := by
  obtain ⟨hfseg, hy, hopen, -⟩ := hM.attach_seg (hF hf) hN hFr hNF
  have hmid : lerp (M.W.sidePt pn tn) (M.W.sidePt pf tf) (1 / 2) ∈ f := by
    grind [segment]
  have hsym : lerp (M.W.sidePt pf tf) (M.W.sidePt pn tn) (1 / 2) =
      lerp (M.W.sidePt pn tn) (M.W.sidePt pf tf) (1 / 2) := by
    grind
  constructor
  · intro hθ1
    subst hθ1
    exact fun hin => hM.not_left_of_after hF hf hFr hN (Ne.symm hNF) hG hp ht hin hfG (auto left_of_side hρ hS hy.symm
        _ _ (by linarith))
  · intro hθ1
    subst hθ1
    exact fun hin => hM.not_left_of_after hF hf hN hFr hNF hG hp ht hin hfG (left_of_side hρ hS hy hmid
        (hopen (1 / 2) ⟨by norm_num, by norm_num⟩) (by linarith))

/-- **A third chord at a tie** is one of the two chords of the tie. -/
theorem tie_third
    (hc : c ∈ F) (hc' : c' ∈ F) (he : e ∈ F) (hne : c ≠ c')
 (hA : M.W.SideAttach c p t) (hA' : M.W.SideAttach c' p t)
    (hE : M.W.SideAttach e p t) : e = c ∨ e = c' := by
  rcases hM.tie_pair hF hc hc' hne hA hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨-, -, h⟩ := hM.tie_shape hF hc hc' hA hA' h1 h2
    grind
  · obtain ⟨-, -, h⟩ := hM.tie_shape hF hc' hc hA' hA h2 h1
    grind

end

/-- A key of a chord is one of two given keys of it with distinct points. -/
theorem key_of_two (hM : WalkAx M) (hc : c ∈ M.Adm)
 (hA : M.W.SideAttach c pa ta) (hB : M.W.SideAttach c pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (hP : M.W.SideAttach c p t) :
    (p = pa ∧ t = ta) ∨ (p = pb ∧ t = tb) := by
  obtain ⟨hseg, -, hopen, -⟩ := hM.attach_seg hc hA hB hAB
  rw [hseg] at hP
  have hP' := hP
  rw [← hseg] at hP'
  rcases hM.attach_endpoint hopen hP with h | h
  · exact Or.inl (auto hM.attach_unique)
  · exact Or.inr (auto hM.attach_unique)

/-! ## Walking along a chain with an invariant -/

section ChainWalk

variable (J : Merge.Junction)

/-- **An invariant propagated across ties** of the right stretch: if `Φ` holds for a chord `f`
at its near attachment, and `f'` is the other chord of the tie at the far attachment of `f`
(both in the right stretch), then `Φ` holds for `f'` at that attachment. -/
def Propag (S₂ : Set (Set Point)) (Φ : Set Point → ℝ → Prop) : Prop :=
  ∀ f f' pn tn pf pb tb, f ∈ J.F₂plus S₂ →
    f' ∈ J.F₂plus S₂ → f' ≠ f → J.whole.model.W.SideAttach f pn tn →
    J.whole.model.W.SideAttach f pf 0 →
    J.whole.model.W.sidePt pn tn ≠ J.whole.model.W.sidePt pf 0 →
    J.whole.model.W.SideAttach f' pf 0 → J.whole.model.W.SideAttach f' pb tb →
    J.whole.model.W.sidePt pb tb ≠ J.whole.model.W.sidePt pf 0 →
    0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn) →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn) <
      ((J.rL1 + J.rL2 : ℕ)) →
    0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + 0) →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + 0) <
      ((J.rL1 + J.rL2 : ℕ)) →
    Φ f (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn)) →
    Φ f' (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + 0))

/-! ## The two invariants -/

/-- **The forward invariant**: chords of `F₂⁺` (other than `f`) with an attachment beyond `lo`
and one inside the right stretch have the latter before `o`. -/
def PhiI (S₂ : Set (Set Point)) (lo : ℝ) (f : Set Point) (o : ℝ) : Prop :=
  ∀ e ∈ J.F₂plus S₂, e ≠ f → ∀ pw tw pb tb,
    J.whole.model.W.SideAttach e pw tw → J.whole.model.W.SideAttach e pb tb →
    J.whole.model.W.sidePt pw tw ≠ J.whole.model.W.sidePt pb tb →
    lo < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw) →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
      ((J.rL1 + J.rL2 : ℕ)) →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) < o

/-- **The backward invariant**: chords of `F₂⁺` (other than `f`) with an attachment in the `C₁`
part and one inside the right stretch before `o` have the latter before `oA` (weakly). -/
def PhiK (S₂ : Set (Set Point)) (oA : ℝ) (f : Set Point) (o : ℝ) : Prop :=
  ∀ e ∈ J.F₂plus S₂, e ≠ f → ∀ pw tw pb tb,
    J.whole.model.W.SideAttach e pw tw → J.whole.model.W.SideAttach e pb tb →
    J.whole.model.W.sidePt pw tw ≠ J.whole.model.W.sidePt pb tb →
    ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw) →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
      ((J.rL1 + J.rL2 : ℕ)) →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ≤ o →
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ≤ oA

/-! ## The ends of a chain -/

section
variable (hP : J.P.Simple) (hS₂ : J.right.model.ChordFamily Q S₂) (hρ : ρ = 1 ∨ ρ = -1)
  (hG : G ∈ J.whole.model.regions (J.F₂plus S₂)) (hh : h ∈ J.F₂plus S₂)
  (hPa : J.whole.model.W.SideAttach h ph th) (hZa : J.whole.model.W.SideAttach h pz tz)
  (hne : J.whole.model.W.sidePt ph th ≠ J.whole.model.W.sidePt pz tz)
  (hS : J.whole.model.SideOf ρ h G)
include hP hS₂ hρ hG hh hPa hZa hne hS

/-- **The backward end** of a chain (orientation `-1`) lies in the `C₁` part before every
non-cut position facing `G` there. -/
theorem back_end
    (hori : 0 < -1 * ρ * ((J.whole.model.W.sidePt ph th).1 -
      (J.whole.model.W.sidePt pz tz).1))
    (hPL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hZout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        ((J.rL1 + J.rL2 : ℕ))))
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    ((J.rL1 + J.rL2 : ℕ)) ≤
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) := by
  have_hC
  have_hgn
  have_hsa_2
  obtain_kx0
  · omega
  · exact_absurd_2

/-- **The forward end** of a chain (orientation `1`) is the shared vertex copy at offset `0`, or
lies in the `C₁` part after every non-cut position facing `G` there. -/
theorem fwd_end
    (hori : 0 < 1 * ρ * ((J.whole.model.W.sidePt ph th).1 -
      (J.whole.model.W.sidePt pz tz).1))
    (hPL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hZout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        ((J.rL1 + J.rL2 : ℕ))))
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (_ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) = 0 ∨
      (((J.rL1 + J.rL2 : ℕ)) ≤
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz)) := by
  have_hC
  have_hgn
  have_hsa
  grind [sideInArc, Model.IsCut, off]
