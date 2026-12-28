module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseHostArc

/-!
# WP-M (X, part 7): the host chain of a region

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q`, the host polygon
`hostPoly Q S R` (simple, H1) without the edge after the host key `g` is the **host chain**
`hostChain Q S R g`.  When `g` is a chord gap, every arc `(l, r)` of `R` is a run of consecutive
chain edges `k_l, …, k_l + d - 1` without wrap-around (`arc_chain`): chain vertex `k_l + j` is the
walk point of the `j`-th host key of the arc.
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

variable {i N s j i_l d : ℕ}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- **The host polygon** of `R`. -/
noncomputable def _root_.Chazelle.Polygon.hostPoly (Q : Polygon) (S : Set (Set Point)) (R : Set Point) : Polygon :=
  ⟨hostPts Q.interiorModel S R⟩

theorem hostPoly_n : (Q.hostPoly S R).n = nk Q.interiorModel S R := by
  simp [Polygon.hostPoly, Polygon.n, hostPts, nk]

theorem hostPoly_vtx (hi : i < nk Q.interiorModel S R) :
    (Q.hostPoly S R).vtx i = hostPt Q.interiorModel.W (hk Q.interiorModel S R i) := by
  have hi' : i < (hostPts Q.interiorModel S R).length := by simpa [hostPts, nk] using hi
  grind [hk, Polygon.vtx, Polygon.hostPoly, hostPts]

/-- At least three host keys. -/
theorem three_le_nk (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ Q.interiorModel.regions S) : 3 ≤ nk Q.interiorModel S R := by
  have hS := hostKeys_finite (U := R) (walkAx_interiorModel hQ) hFam.2.1 hFam.1
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := auto three_le
  unfold nk
  rw [hostKeyList_eq hS, Finset.length_sort]
  exact_2_3

/-- **The host chain**: the host polygon without the edge after the host key `g`. -/
noncomputable def hostChain (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (g : ℕ)
    (h3 : 3 ≤ nk Q.interiorModel S R) : Chain where
  P := Q.hostPoly S R
  s := (g + 1) % nk Q.interiorModel S R
  m := nk Q.interiorModel S R - 1
  one_le := by omega
  add_one_le := by rw [hostPoly_n]; omega

variable {g : ℕ} {h3 : 3 ≤ nk Q.interiorModel S R}

theorem hostChain_m : (hostChain Q S R g h3).m = nk Q.interiorModel S R - 1 := rfl

/-- **The chain vertices** are the walk points of the host keys from `g + 1` on. -/
theorem hostChain_vertex (k : ℕ) :
    (hostChain Q S R g h3).vertex k = hostPt Q.interiorModel.W
      (hk Q.interiorModel S R (((g + 1) % nk Q.interiorModel S R + k) %
        nk Q.interiorModel S R)) := by
  show (Q.hostPoly S R).vtx (((g + 1) % nk Q.interiorModel S R + k) % (Q.hostPoly S R).n) = _
  rw [hostPoly_n, hostPoly_vtx (auto Nat.mod_lt)]

/-- Mod arithmetic of chain indices. -/
theorem chain_idx (hs : s < N) (hi : i < N) :
    (s + (i + N - s) % N + j) % N = (i + j) % N := by
  rw [Nat.add_mod (s + (i + N - s) % N) j, add_steps_mod hs hi, Nat.add_mod_mod]

set_option hygiene false

local macro "have_e1_2" : tactic => `(tactic| (
    have := e1.trans e2.symm
    rcases Nat.lt_or_ge ((i_l + (j - 1)) % N + 1) N with h1 | h1 <;>
      rcases Nat.lt_or_ge (g + 1) N with h2 | h2))

/-- **An arc is a run of chain edges without wrap-around**: for a chord gap `g`, the chain index
`k_l` of the start `l = hk i_l` of an arc and its number `d` of gaps satisfy `k_l + d ≤ m`. -/
theorem arc_chain (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    (hg : g < nk Q.interiorModel S R)
    (hgc : ChordGap Q.interiorModel S R g) {l r : ℝ} (harc : Q.interiorModel.IsArc S R l r)
 (hil : i_l < nk Q.interiorModel S R) (hd0 : 0 < d)
    (hdN : d < nk Q.interiorModel S R)
    (hr : hk Q.interiorModel S R ((i_l + d) % nk Q.interiorModel S R) = r)
    (hinner : ∀ j, 0 < j → j < d →
      sideInArc l r (hk Q.interiorModel S R ((i_l + j) % nk Q.interiorModel S R)))
    (hgaps : ∀ j, j < d → ∀ y : ℝ, 0 ≤ y → y < Q.interiorModel.W.n →
      sideInArc (hk Q.interiorModel S R ((i_l + j) % nk Q.interiorModel S R))
        (hk Q.interiorModel S R ((i_l + (j + 1)) % nk Q.interiorModel S R)) y →
      sideInArc l r y) :
    (i_l + nk Q.interiorModel S R - (g + 1) % nk Q.interiorModel S R) %
      nk Q.interiorModel S R + d ≤ nk Q.interiorModel S R - 1 := by
  set M := Q.interiorModel
  set N := nk M S R
  set s := (g + 1) % N with hs
  have hsN : s < N := auto Nat.mod_lt
  set kl := (i_l + N - s) % N with hkl
  have hklN : kl < N := auto Nat.mod_lt
  obtain ⟨c, hc, p, p', t, t', hA, hB, ha, hb, hAB⟩ := hgc
  by_contra hwrap
  have hj : 0 < N - kl ∧ N - kl ≤ d := by omega
  apply (show ∀ j, 0 < j → j ≤ d → (i_l + j) % N ≠ s by
      intro j hj0 hjd he
      rcases hjd.lt_or_eq with hjd | hjd
      · exact harc.2.2.2.2.2.1 _ (hinner j hj0 hjd) (he ▸ ⟨c, hc, p', t', hB, hb⟩)
      · -- the last gap of the arc would be the chord gap `g`
        subst hjd
        have hg' : (i_l + (j - 1)) % N = g := by
          have e1 : ((i_l + (j - 1)) % N + 1) % N = s := by
            grind
          have e2 : (g + 1) % N = s := rfl
          have hgl : (i_l + (j - 1)) % N < N := auto Nat.mod_lt
          -- `x ↦ (x + 1) % N` is injective on `[0, N)`
          by_contra hne'
          rcases Nat.lt_or_gt_of_ne hne' with h | h
          · have_e1_2
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
            · rw [Nat.mod_eq_of_lt h1, show g + 1 = N by omega, Nat.mod_self] at this; omega
            all_goals omega
          · have_e1_2
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
            · omega
            · rw [show (i_l + (j - 1)) % N + 1 = N by omega, Nat.mod_self,
                Nat.mod_eq_of_lt h2] at this; omega
            omega
        have hN2 : 2 ≤ N := by omega
        exact not_arc_and_chord (walkAx_interiorModel hQ) hFam.2.1 hFam.1 hN2 hg (by
            refine ⟨l, r, harc, fun y hy0 hyn hy => ?_⟩
            grind) ⟨c, hc, p, p', t, t', hA, hB, ha, hb, hAB⟩) (N - kl) hj.1 hj.2
  have := chain_idx (j := N - kl) hsN hil
  rw [← hkl, show s + kl + (N - kl) = s + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hsN] at this
  omega
