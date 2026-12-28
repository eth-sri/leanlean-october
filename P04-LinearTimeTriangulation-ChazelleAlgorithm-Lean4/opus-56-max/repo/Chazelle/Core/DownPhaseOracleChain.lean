module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutPiece
public import Chazelle.Core.Lemma41Host
public import Chazelle.Core.DownPhaseTransSide

/-!
# WP-M (E7-B, part 1): the chain of an interior subarc

For the interior oracles (finding E7-B), a subarc of the interior walk of `Q` spanning the input
vertices `a, a + 1, …, a + m` (indices modulo `n`) is served through the chain `subChain Q a m` of
`Q` (host `Host.whole`, start `a`, `m` edges; it may pass the last edge `e_{n-1}`):
* its chain model is an `OkModel` (`okModel_sub`);
* read from the walk vertex `uStart` (`a` if `LeftInside Q`, else the reversed index of vertex
  `a + m`), the interior walk visits the tour of the chain read from `jStart` (`0`, resp. `m`):
  the chain's vertices upward, resp. downward (`iw_tour`);
* hence the interior walk satisfies `PieceWalk` for the chain (`pieceWalk_sub`): one stretch of
  the chain model's walk, or two meeting at its top.
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideE)

variable {n r d : ℕ}

/-- **The chain of the input vertices `a, …, a + m`** of `Q`. -/
def subChain (Q : Polygon) (a m : ℕ) (hm1 : 1 ≤ m) (hm : m + 1 ≤ Q.n) : Chain :=
  ⟨Q, a, m, hm1, hm⟩

variable {Q : Polygon} {a m : ℕ} {hm1 : 1 ≤ m} {hm : m + 1 ≤ Q.n}

theorem subChain_vertex (k : ℕ) : (subChain Q a m hm1 hm).vertex k = Q.vtx ((a + k) % Q.n) := rfl

/-- **The chain model of a chain of the geometry polygon is served by the oracles.** -/
theorem okModel_sub {P : Polygon} (hG : P.GoodEnv) {hm' : m + 1 ≤ P.sheared.n} :
    OkModel P (subChain P.sheared a m hm1 hm').model := by
  have_hQn
  refine ⟨Host.whole P.n, subChain P.sheared a m hm1 hm', by simp [HostOk, Host.whole],
    by rw [hQn]; exact L41.hostRegular_whole (by omega), ?_, ?_, rfl⟩
  · have := auto L41.poly_whole P.sheared; rw [hQn] at this; exact this.symm
  · exact (shearInvariance P.epsOf P).1 hG.1

/-- The start of the interior walk's pass along the chain. -/
noncomputable def uStart (Q : Polygon) (a m : ℕ) : ℕ := by
  classical
  exact if Q.LeftInside then a % Q.n else Q.n - 1 - (a + m) % Q.n

/-- The tour position of the chain from which the interior walk reads it. -/
noncomputable def jStart (Q : Polygon) (m : ℕ) : ℕ := by
  classical
  exact if Q.LeftInside then 0 else m

/-- Reversed indices: `n - 1 - ((n - 1 - r + d) mod n) = (r + n - d) mod n`. -/
theorem rev_idx (hr : r < n) (hd : d < n) :
    n - 1 - ((n - 1 - r + d) % n) = (r + n - d) % n := by
  rcases Nat.lt_or_ge d (r + 1) with h | h
  · rw [Nat.mod_eq_of_lt (by omega : n - 1 - r + d < n),
      show r + n - d = (r - d) + n by omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt]
    omega
  · rw [show n - 1 - r + d = (d - r - 1) + n by omega, Nat.add_mod_right,
      auto Nat.mod_eq_of_lt, auto Nat.mod_eq_of_lt]
    omega

/-- `(a + (m - d)) mod n = ((a + m) mod n + n - d) mod n` for `d ≤ m`, `d < n`. -/
theorem sub_idx {a m : ℕ} (hn : 0 < n) (hd : d ≤ m) (hdn : d < n) :
    (a + (m - d)) % n = ((a + m) % n + n - d) % n := by
  have h1 := Nat.div_add_mod (a + m) n
  have hr : (a + m) % n < n := Nat.mod_lt _ hn
  generalize (a + m) / n = q at h1
  generalize (a + m) % n = r at h1 hr ⊢
  rcases Nat.lt_or_ge r d with h | h
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · grind
      · exact ⟨q - 1, by omega⟩
    rw [show a + (m - d) = (r + n - d) + n * q' by grind, Nat.add_mul_mod_self_left]
  · rw [show a + (m - d) = (r - d) + n * q by omega, Nat.add_mul_mod_self_left, show r + n - d = (r - d) + n by omega, Nat.add_mod_right]

/-- **The interior walk visits the tour of the chain.** -/
theorem iw_tour (hQn : 1 ≤ Q.n) (hd : d ≤ m) :
    Q.interiorWalk.vtx ((uStart Q a m + d) % Q.interiorWalk.n) =
      (subChain Q a m hm1 hm).tourV (jStart Q m) d := by
  have hn : Q.interiorWalk.n = Q.n := Trans.iw_n
  rw [hn]
  unfold uStart jStart
  by_cases hL : Q.LeftInside
  · simp only [hL, ↓reduceIte]
    rw [ShootCut.tourV_up _ hd, Trans.iw_vtx_left hL, subChain_vertex, Nat.mod_add_mod]
  · simp only [hL, ↓reduceIte]
    rw [show (subChain Q a m hm1 hm).tourV m d =
        (subChain Q a m hm1 hm).vertex (m - d) from ShootCut.tourV_down _ hd, Trans.iw_vtx_right hL (auto Nat.mod_lt), subChain_vertex]
    congr 1
    rwd [auto rev_idx (auto Nat.mod_lt), sub_idx]
