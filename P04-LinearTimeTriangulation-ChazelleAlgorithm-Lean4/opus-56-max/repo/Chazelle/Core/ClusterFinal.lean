module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterFlagH

/-!
# WP-I, part 64: the final state — clusters and the size of `D*`

* `reach_items`: at the end of the driver (empty stack), a reachability through unflagged
  vertices stays in one finished segment; `class_card`: a class of an exact labelling of the
  reachability has at most `s` vertices;
* `H_card`: the light levels of the least frequent residue hold at most `μ / k'` vertices;
* `dstar_bound`: `|D| + |H| ≤ 7 k²`.
-/

namespace Chazelle.Core.Cluster

@[expose] public section

section reach

variable {G : Env}

variable {μ k s : ℕ} {H : Finset ℕ} {slab : ℕ → ℕ} {Adj : ℕ → ℕ → Prop} {act : ℕ → ℕ}
  {fin : Finset (ℕ × ℕ)} {D : Finset ℕ} {nsp : ℕ}

section
variable (hI : SInv μ k s H slab Adj act [] fin D nsp)
  (hstep : ∀ u w, G.Step u w → Adj u w ∧ u ∉ H ∧ u ∉ D ∧ w ∉ H ∧ w ∉ D)
include hI hstep

/-- **Reachability stays in a finished segment.** -/
theorem reach_items
    {p : ℕ × ℕ} (hp : p ∈ fin) {x y : ℕ} (hx : x ∈ items act p) (hr : G.Reach x y) :
    y ∈ items act p := by
  induction hr with
  | refl => omega
  | tail _ hst ih =>
    obtain ⟨hadj, h1, h2, h3, h4⟩ := auto hstep
    obtain ⟨q, hq, hbq, hcq⟩ := auto hI.edge
    by_cases hqp : q = p
    · grind
    · exact absurd (Finset.disjoint_left.mp (hI.disj q p hq (Or.inr hp) hqp) hbq) (not_not.mpr ih)

/-- **A label class has at most `s` vertices.** -/
theorem class_card
    {lab : ℕ → ℕ} {X : Finset ℕ} (hX : ∀ v ∈ X, v < μ ∧ v ∉ H ∧ v ∉ D)
    (hlab : ∀ x ∈ X, ∀ y ∈ X, lab x = lab y → G.Reach x y) (l : ℕ) :
    (X.filter fun v => lab v = l).card ≤ s := by
  by_cases hne : (X.filter fun v => lab v = l).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    simp only [Finset.mem_filter] at hx0
    obtain ⟨hμ0, hH0, hD0⟩ := hX x0 hx0.1
    obtain ⟨p, hp, hxp⟩ := auto hI.cover x0
    have hpf := hp.resolve_left (by simp)
    calc _ ≤ (items act p).card := Finset.card_le_card (by grind [reach_items])
      _ = len p := items_card (hI.inj p hp)
      _ ≤ s := hI.small p hpf
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end

end reach

/-- The light residue. -/
theorem mod_light {l k ρ : ℕ} (hk : 0 < k) (hρ : ρ < k) :
    (l + (k - 1 - ρ)) % k = k - 1 ↔ l % k = ρ := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show k - 1 - ρ < k by omega)]
  have h := Nat.mod_lt l hk
  generalize l % k = r at h ⊢
  by_cases hr : r + (k - 1 - ρ) < k
  · rw [Nat.mod_eq_of_lt hr]; omega
  · rw_auto_2

/-- **The least frequent residue class is small.** -/
theorem minres_card {μ k ρ : ℕ} {f : ℕ → ℕ} (hf : ∀ v, v < μ → f v < k)
    (hmin : ∀ r, r < k → cntBelow f μ ρ ≤ cntBelow f μ r) : k * cntBelow f μ ρ ≤ μ := by
  calc k * cntBelow f μ ρ = ∑ _r ∈ Finset.range k, cntBelow f μ ρ := by simp
    _ ≤ ∑ r ∈ Finset.range k, cntBelow f μ r :=
        auto Finset.sum_le_sum
    _ = μ := by
      rw [sum_cntBelow]; unfold cntLt
      rw [auto Finset.filter_true_of_mem]; simp

/-- **The size of `D*`.** -/
theorem dstar_bound {μ k k' s D H : ℕ} (hk : 1 ≤ k) (hμ : 0 < μ) (hμk : μ ≤ k ^ 3)
    (hk' : k' = min k μ) (hs : s = min (k' * k') μ) (hD : s * D ≤ 6 * k' * μ)
    (hH : k' * H ≤ μ) : D + H ≤ 7 * k ^ 2 := by
  rcases Nat.le_total k μ with hkμ | hkμ
  · have e : k' = k := by omega
    subst e
    have hH' : H ≤ k' ^ 2 := by
      have : k' * H ≤ k' * k' ^ 2 := by
        have e3 : k' * k' ^ 2 = k' ^ 3 := by ring
        omega
      exact auto Nat.le_of_mul_le_mul_left
    have hD' : D ≤ 6 * k' ^ 2 := by
      rcases Nat.le_total (k' * k') μ with h | h
      · rw [hs, min_eq_left h] at hD
        exact Nat.le_of_mul_le_mul_left (by
            calc k' * k' * D ≤ 6 * k' * μ := hD
              _ ≤ 6 * k' * k' ^ 3 := Nat.mul_le_mul_left _ hμk
              _ = k' * k' * (6 * k' ^ 2) := by ring) (auto Nat.mul_pos)
      · rw [hs, min_eq_right h] at hD
        have : μ * D ≤ μ * (6 * k') := by
          grind
        have := Nat.le_of_mul_le_mul_left this hμ
        have : k' ≤ k' ^ 2 := by nlinarith
        omega
    omega
  · have e : k' = μ := by omega
    subst e
    have hs' : s = k' := by rw [hs]; exact min_eq_right (Nat.le_mul_of_pos_left _ hμ)
    have hD' : D ≤ 6 * k' := auto Nat.le_of_mul_le_mul_left _ hμ
    have hH' : H ≤ 1 := auto Nat.le_of_mul_le_mul_left _ hμ
    have : k ≤ k ^ 2 := by nlinarith
    omega

/-- The cluster size is at most `k²`. -/
theorem s_le_sq {μ k k' s : ℕ} (hk' : k' = min k μ) (hs : s = min (k' * k') μ) : s ≤ k ^ 2 := by
  have : k' * k' ≤ k * k := auto Nat.mul_le_mul
  rw [sq]; omega
