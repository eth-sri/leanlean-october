module

public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreStretch

/-!
# WP-E, the search: what a failed test at a node chord end tells

`side_after`: just after a key `k`, the side of an interval `(a, b)` is `k = a ∨ k ∈ (a, b)`.

`end_side`: if the test at a position `a` strictly inside the arc `Aᵢ` gave a chord `aa'` that
fails `CountOK`, the good vertex `X` (whose chord succeeds, from `Aᵢ` to `Aⱼ`) is on the side
of `(ka, ka')` that contains the points just after the start `aⱼ` of `Aⱼ` (`prune`): it is in
`(ka, ka')` iff `aⱼ = ka ∨ aⱼ ∈ (ka, ka')`.  The search computes this bit with key comparisons.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft sideInArc)

variable {a b ka kf kx aj bj ai bi ta ta' tx tx' : ℝ} {R ea ex : Set Point} {pa pa' px px' : ℕ}

theorem lt_after (a k : ℝ) : ∀ᶠ ε in 𝓝[>] 0, (a < k + ε ↔ a ≤ k) := by
  by_cases h : a ≤ k
  · filter_upwards_self_mem_nhdsWithin_2
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < a - k by linarith)] with ε hε
    grind

theorem after_lt (b k : ℝ) : ∀ᶠ ε in 𝓝[>] 0, (k + ε < b ↔ k < b) := by
  by_cases h : k < b
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < b - k by linarith)] with ε hε
    grind
  · filter_upwards_self_mem_nhdsWithin_2

/-- **The side just after a key.** -/
theorem side_after (hab : a ≠ b) (k : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, (sideInArc a b (k + ε) ↔ (k = a ∨ sideInArc a b k)) := by
  filter_upwards [lt_after a k, after_lt b k] with ε h1 h2
  grind [sideInArc]

/-- Just after its start, a key interval contains the keys. -/
theorem after_start (a b : ℝ) : ∀ᶠ ε in 𝓝[>] 0, sideInArc a b (a + ε) := by
  by_cases hab : a = b
  · subst hab
    filter_upwards [self_mem_nhdsWithin] with ε hε
    grind [sideInArc]
  · filter_upwards [side_after hab a] with ε h
    grind

/-- **The side of the good vertex** after a failed test at `a`, from `prune`. -/
theorem end_side (hakf : ka ≠ kf)
    (hpr : ∀ y, sideInArc aj bj y → (sideInArc ka kf kx ↔ sideInArc ka kf y)) :
    sideInArc ka kf kx ↔ (aj = ka ∨ sideInArc ka kf aj) := by
  obtain ⟨ε⟩ := ((after_start aj bj).and (side_after hakf aj)).exists
  grind

/-- **The side of the good vertex after a failed test**, in the terms of `prune`. -/
theorem prune_side {M : Model} (hM : WalkAx M) {S : Set (Set Point)}
    (hfin : S.Finite) (hne : S.Nonempty)
    (hAi : M.IsArc S R ai bi) (hAj : M.IsArc S R aj bj) (hij : ai ≠ aj)
 (hea : ea ∈ M.Adm)
    (hA : M.W.SideAttach ea pa ta) (hA' : M.W.SideAttach ea pa' ta')
    (hAA' : M.W.sidePt pa ta ≠ M.W.sidePt pa' ta') (hka : sideInArc ai bi (pa + ta))
 (hex : ex ∈ M.Adm)
    (hX : M.W.SideAttach ex px tx) (hX' : M.W.SideAttach ex px' tx')
    (hXX' : M.W.sidePt px tx ≠ M.W.sidePt px' tx') (hkx : ClosedArc ai bi (px + tx))
    (hkx' : ClosedArc aj bj (px' + tx'))
    (hgood : CountOK M S R (px + tx) (px' + tx')) (hbad : ¬ CountOK M S R (pa + ta) (pa' + ta'))
    (hxa : px + tx ≠ pa + ta) (hxa' : px + tx ≠ pa' + ta') :
    sideInArc (pa + ta) (pa' + ta') (px + tx) ↔
      (aj = pa + ta ∨ sideInArc (pa + ta) (pa' + ta') aj) :=
  end_side (WalkAx.key_ne_of_pt_ne hA hA' hAA') (prune hM hfin hne hAi hAj hij hea hA hA' hAA' hka
    hex hX hX' hXX' hkx hkx' hgood hbad hxa hxa').2
