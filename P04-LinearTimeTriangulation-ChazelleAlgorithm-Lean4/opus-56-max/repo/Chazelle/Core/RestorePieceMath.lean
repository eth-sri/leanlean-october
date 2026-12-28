module

public import Chazelle.Auto
public import Chazelle.Core.RestoreStretch
public import Chazelle.Core.ShootCutPiece

/-!
# WP-E, the search: the stretches of a kind-1 piece

A kind-1 piece whose walk vertices are read from the tour position `J` of its chain (`J = 0`
upward, `J = m` downward) agrees with the chain's model walk on one stretch from
`g' = 6 + tpos J` of length `m`, or on two stretches (`L₁ = 2m - tpos J`, then from `6`).
-/

namespace Chazelle.Core.Restore

@[expose] public section


variable {M : Model} {Cα : Chain} {p₀ J s h : ℕ}

/-- **The stretches of a kind-1 piece.** -/
theorem piece_stretches (hp₀ : p₀ < M.W.n)
    (hmn : Cα.m < M.W.n)
    (hV : ∀ d, d ≤ Cα.m → M.W.vtx ((p₀ + d) % M.W.n) = Cα.tourV J d) :
    (Cα.tpos J + Cα.m ≤ 2 * Cα.m → Stretch M Cα p₀ (6 + Cα.tpos J) Cα.m) ∧
    (2 * Cα.m < Cα.tpos J + Cα.m →
      Stretch M Cα p₀ (6 + Cα.tpos J) (2 * Cα.m - Cα.tpos J) ∧
      Stretch M Cα ((p₀ + (2 * Cα.m - Cα.tpos J)) % M.W.n) 6 (Cα.m - (2 * Cα.m - Cα.tpos J))) := by
  have ht := WalkEmbed.tpos_lt Cα J
  refine ⟨fun hs => ⟨fun d hd => ?_, hp₀, Cα.one_le, hmn, by omega, by omega⟩, fun hs => ⟨⟨fun d hd => ?_,
    hp₀, by omega, by omega, by omega, by omega⟩, ⟨fun d hd => ?_, auto Nat.mod_lt,
    by omega, by omega, le_rfl, by omega⟩⟩⟩
  · rwd [hV d hd, WalkEmbed.walk_tour]
  · rwd [hV, WalkEmbed.walk_tour]
  · rwd [show ((p₀ + (2 * Cα.m - Cα.tpos J)) % M.W.n + d) % M.W.n =
        (p₀ + ((2 * Cα.m - Cα.tpos J) + d)) % M.W.n by
        grind, hV, show (6 + d) % Cα.model.W.n =
        (6 + Cα.tpos J + (2 * Cα.m - Cα.tpos J) + 7 + d) % Cα.model.W.n by
        rw [WalkEmbed.cm_n Cα, show 6 + Cα.tpos J + (2 * Cα.m - Cα.tpos J) + 7 + d =
          (6 + d) + (2 * Cα.m + 7) by omega, Nat.add_mod_right], WalkEmbed.walk_after]

/-- **The direction test**: the height vertex `h` of the piece's first vertex is the chain's first
vertex iff the walk goes up the chain. -/
theorem dir_correct {Q : Polygon} (hDH : Q.DistinctHeights)
    (hQ : Cα.P = Q) (hh : h < Q.n) (hsP : Cα.s < Q.n) (hsn : s < M.W.n)
    (hy : (Q.vtx h).2 = (M.W.vtx s).2)
    (hdir : (∀ d, d ≤ Cα.m → M.W.vtx ((s + d) % M.W.n) = Cα.vertex d) ∨
      (∀ d, d ≤ Cα.m → M.W.vtx ((s + d) % M.W.n) = Cα.vertex (Cα.m - d))) :
    ∀ d, d ≤ Cα.m → M.W.vtx ((s + d) % M.W.n) = Cα.tourV (if h = Cα.s then 0 else Cα.m) d := by
  have h1 := Cα.one_le
  have hmn := Cα.add_one_le
  rw [hQ] at hmn
  have hs0 : (s + 0) % M.W.n = s := by rw [Nat.add_zero, Nat.mod_eq_of_lt hsn]
  rcases hdir with hu | hd
  · have e := hu 0 (Nat.zero_le _)
    rw [hs0, show Cα.vertex 0 = Q.vtx Cα.s by
        unfold Chain.vertex Chain.edgeIdx; rw [hQ, Nat.add_zero, Nat.mod_eq_of_lt hsP]] at e
    rw [ite_eq_left (by by_contra hne; exact auto hDH h Cα.s)]
    intro d hd'; rw [hu d hd', ShootCut.tourV_up Cα hd']
  · have e := hd 0 (Nat.zero_le _)
    rw [hs0, Nat.sub_zero, show Cα.vertex Cα.m = Q.vtx ((Cα.s + Cα.m) % Q.n) by
        unfold Chain.vertex Chain.edgeIdx; grind] at e
    have hne : (Cα.s + Cα.m) % Q.n ≠ Cα.s := by
      intro h'
      by_cases hc : Cα.s + Cα.m < Q.n
      · rw [Nat.mod_eq_of_lt hc] at h'; omega
      · rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt] at h'; omega
    have hhs : h = (Cα.s + Cα.m) % Q.n := by
      by_contra hne'; exact auto hDH h _ hh (Nat.mod_lt (Cα.s + Cα.m) (by omega : 0 < Q.n))
    rwd [ite_eq_right]
    intro d hd'; rw [hd d hd', ShootCut.tourV_down Cα hd']
