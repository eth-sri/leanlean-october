module

public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitL5

/-!
# WP-F, init part 11: the areas of a normal form readable below a bound

`NFWithin m B E N` (the normal form can be read from every memory agreeing with `m` below `E`)
puts every word the initialisation reads below `E` (`nf_areas`): the header, the chord, region
and arc records, the sequence table and the exit lists.  The exit lists are reached through two
pointers (`robust_addr3`).
-/

namespace Chazelle.Core.Gran

open NFLoc

@[expose] public section

variable {E b₁ p₂ t v B : ℕ} {m : ℕ → ℕ}

/-- A word reached through the sum of two pointers, the second one below the bound, that robustly
holds a value lies below the bound. -/
theorem robust_addr3 (hp₂ : p₂ < E)
    (h : Robust E m fun m' => m' (m' b₁ + m' p₂ + t) = v) : m b₁ + m p₂ + t < E := by
  have_hb₁

/-- **The areas of a normal form readable below `E`.** -/
theorem nf_areas {N : NF} (h : NFWithin m B E N) :
    B + 7 < E ∧
    (∀ i, i < N.nChords → m (B + 3) + 5 * i + 4 < E) ∧
    (∀ r, r < N.nRegions → m (B + 5) + 5 * r + 4 < E) ∧
    (∀ r, r < N.nRegions → ∀ t, t < (N.region r).chords.length →
      m (B + 7) + m (m (B + 5) + 5 * r + 3) + t < E) ∧
    (∀ j, j < N.arcs.length → m (B + 4) + 5 * j + 4 < E) ∧
    (∀ j, j < N.seq.length → m (B + 6) + j < E) := by
  have hB := robust_addr fun m' hm' => (h m' hm').2.2.2.2.1
  refine ⟨by omega, fun i hi => ?_, fun r hr => ?_, fun r hr t ht => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · have_robust_addr2_2
  · have_robust_addr2
  · have hp : m (B + 5) + 5 * r + 3 < E := by
      have_robust_addr2
    have := robust_addr3 (b₁ := B + 7) (t := t)
      (v := (N.region r).chords.getD t 0) hp fun m' hm' => by
        have_h
        grind
    omega
  · have_robust_addr2_3
  · have := robust_addr2
      fun m' hm' => (h m' hm').2.2.2.2.2.2.2.2.1 j hj
    omega
