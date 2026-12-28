module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseExtractGeom

/-!
# WP-M (X, part 12): the pieces of an arc on the host chain

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q` (`Ctx`), a chord gap
`g` and an arc `(l, r)` of `R` with data `ArcData … i_l d`:

* chain vertex `kl + j` of the host chain is the walk point of the `j`-th host key of the arc
  (`vertex_arc`), where `kl` is the chain index of `l`;
* the chain edge `kl + j` (`j < d`) is a piece of one interior walk edge `p` (modulo `n`),
  traversed in the same direction (`piece`);
* at an inner host key (a walk vertex), the pieces before and after meet at the walk vertex
  (`piece_inner`).
-/

namespace Chazelle.Core.Extract

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideLeft sideLeftOf)
open Chazelle.Geometry (lerp)
open DownHost
open ArcT (wrapK)

variable {i_l n p d j p' : ℕ} {y l r : ℝ}

/-- The hypotheses on the region. -/
structure Ctx (Q : Polygon) (S : Set (Set Point)) (R : Set Point) : Prop where
  hQ : Q.Simple
  hFam : Q.interiorModel.ChordFamily Q S
  hne : S.Nonempty
  hR : R ∈ Q.interiorModel.regions S

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

namespace Ctx

variable (X : Ctx Q S R)
include X

theorem walkAx : WalkAx Q.interiorModel := walkAx_interiorModel X.hQ

theorem three : 3 ≤ nk Q.interiorModel S R := three_le_nk X.hQ X.hFam X.hne X.hR

end Ctx

/-- The chain index of the host key `i`. -/
noncomputable def kIdx (N g i : ℕ) : ℕ := (i + N - (g + 1) % N) % N

attribute [grind =] kIdx

variable {g : ℕ} {h3 : 3 ≤ nk Q.interiorModel S R}

/-- **The chain vertices along an arc.** -/
theorem vertex_arc (X : Ctx Q S R) (hil : i_l < nk Q.interiorModel S R) (j : ℕ) :
    (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j) =
      hostPt Q.interiorModel.W (hk Q.interiorModel S R ((i_l + j) % nk Q.interiorModel S R)) := by
  rw [hostChain_vertex, ← add_assoc]
  unfold kIdx
  rw [chain_idx (auto Nat.mod_lt) hil]

/-- The walk point of an unwrapped key in `[p, p + 1)` is at position `(p mod n, key - p)`. -/
theorem wrapK_edge (hp : p < 2 * n) (hy1 : p ≤ y)
    (hy2 : y < p + 1) : wrapK n y = ((p % n : ℕ)) + (y - p) := by
  unfold wrapK
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by exact_mod_cast (lt_of_le_of_lt hy1 h))]; ring
  · have_hpn_2
    rwd [Nat.mod_eq_sub_mod hpn, Nat.mod_eq_of_lt]
    push_cast [hpn]; ring

/-- **A piece of an arc**: chain edge `kl + j` lies on interior walk edge `p` (mod `n`). -/
theorem piece (X : Ctx Q S R)
    (hA : ArcData Q.interiorModel S R l r i_l d) (hj : j < d) :
    ∃ p, p < 2 * Q.interiorModel.W.n ∧
      p ≤ ukey Q.interiorModel S R i_l j ∧
      ukey Q.interiorModel S R i_l (j + 1) ≤ p + 1 ∧
      (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j) =
        lerp (Q.interiorModel.W.vtx (p % Q.interiorModel.W.n))
          (Q.interiorModel.W.vtx ((p % Q.interiorModel.W.n + 1) % Q.interiorModel.W.n))
          (ukey Q.interiorModel S R i_l j - p) ∧
      (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j + 1) =
        lerp (Q.interiorModel.W.vtx (p % Q.interiorModel.W.n))
          (Q.interiorModel.W.vtx ((p % Q.interiorModel.W.n + 1) % Q.interiorModel.W.n))
          (ukey Q.interiorModel S R i_l (j + 1) - p) ∧
      ∀ y, ukey Q.interiorModel S R i_l j ≤ y → y ≤ ukey Q.interiorModel S R i_l (j + 1) →
        hostPt Q.interiorModel.W (wrapK Q.interiorModel.W.n y) =
          lerp (Q.interiorModel.W.vtx (p % Q.interiorModel.W.n))
            (Q.interiorModel.W.vtx ((p % Q.interiorModel.W.n + 1) % Q.interiorModel.W.n))
            (y - p) := by
  have hM := X.walkAx
  have hF := X.hFam.2.1
  have hfin := X.hFam.1
  have hdN := hA.hdN
  obtain ⟨p, hp1, hp2, hp3, hq⟩ := auto arc_piece
  have hjj := auto ukey_mono hM hF hfin hA.hil (Nat.lt_succ_self j)
  refine ⟨p, hp3, hp1, hp2, ?_, ?_, hq⟩
  · rw [vertex_arc X hA.hil, ← auto wrapK_ukey hM hF hfin hA.hil]
    grind
  · rw [add_assoc, vertex_arc X hA.hil, ← auto wrapK_ukey hM hF hfin hA.hil]
    grind

/-- **Inner host keys are integers.** -/
theorem ukey_inner_int (X : Ctx Q S R)
    (hA : ArcData Q.interiorModel S R l r i_l d) (hj0 : 0 < j) (hjd : j < d) :
    ∃ k : ℕ, ukey Q.interiorModel S R i_l j = k := by
  obtain ⟨⟨k, hk⟩, -⟩ := hA.inner j hj0 hjd
  have hdN := hA.hdN
  rw [auto ukey_eq_unwrap X.walkAx X.hFam.2.1 X.hFam.1 hA.hil, hk]
  unfold unwrapK
  split_ifs
  · grind
  · exact ⟨k + Q.interiorModel.W.n, by grind⟩

/-- **At an inner host key the pieces meet at a walk vertex**: the piece before ends at the end of
its walk edge, the piece after starts at the start of the next one. -/
theorem piece_inner (K : ℕ)
    (hK : ukey Q.interiorModel S R i_l j = K)
    (hp1 : p ≤ ukey Q.interiorModel S R i_l j)
    (hp2 : ukey Q.interiorModel S R i_l (j + 1) ≤ p + 1)
    (hlt : ukey Q.interiorModel S R i_l j < ukey Q.interiorModel S R i_l (j + 1))
    (hp1' : p' ≤ ukey Q.interiorModel S R i_l (j - 1))
    (hp2' : ukey Q.interiorModel S R i_l (j - 1 + 1) ≤ p' + 1)
    (hlt' : ukey Q.interiorModel S R i_l (j - 1) < ukey Q.interiorModel S R i_l j)
    (hj0 : 0 < j) : p = K ∧ p' + 1 = K := by
  rw [Nat.sub_add_cancel hj0] at hp2'
  rw [hK] at hp1 hlt hp2' hlt'
  constructor
  · have h1 : p ≤ K := by exact_mod_cast hp1
    have h2' : K < p + 1 := by exact_mod_cast (lt_of_lt_of_le hlt hp2)
    omega
  · have h1' : p' < K := by exact_mod_cast (lt_of_le_of_lt hp1' hlt')
    have h2 : K ≤ p' + 1 := by exact_mod_cast hp2'
    omega
