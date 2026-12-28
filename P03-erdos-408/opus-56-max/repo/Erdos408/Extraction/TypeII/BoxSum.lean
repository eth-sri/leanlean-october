module

public import Erdos408.Extraction.TypeII.Grid
public import Erdos408.Extraction.TypeII.Endpoint

/-!
# The main term of one box

On a box `m ∈ (λ, λ(1+δ)]`, `n ∈ (μ, μ(1+δ)]` with `x/κ ≤ λμ ≤ κx`, expand the endpoint
into monomials `𝒲_S R_S`, write `R_S = 𝒩 F_S` with `F_S = clamp(R_S / 𝒩)` (exact, since
`|R_S| ≤ 𝒩` on `[1, x²]`), and apply `typeII_box` to each monomial. The distinguished bands
of a monomial satisfy the window and gap conditions by the cluster layout, and `F_S` is
invariant under their primes.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset

/-- Restricting a real sum over `[⌈μ⌉, ⌊2μ⌋]` to `(⌊μ⌋, ⌊μ(1+δ)⌋]`. -/
theorem sum_Icc_ite_Ioc_real {mu δ : ℝ} (hmu : 0 ≤ mu) (hδ : δ ≤ 1) (f : ℕ → ℝ) :
    ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, (if n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ then f n else 0) =
      ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, f n := by
  rw [← sum_subset (show Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ ⊆ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊ by
      intro n hn
      obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
      have  := (Nat.floor_lt hmu).1 h1
      exact mem_Icc.2 ⟨Nat.ceil_le.2 this.le, h2.trans (Nat.floor_le_floor (by nlinarith))⟩) fun n _ hn => by grind]
  exact sum_congr rfl fun n hn => by grind

/-- The data of the endpoint expansion at `x`: the cluster layout, the harmonic masses, small
band primes, and the bound `𝒩` for the remainders on `[1, x²]`. -/
structure EndpointData (q cw : ℝ) (K : ℕ) (CN x : ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) (𝒩 : ℝ) : Prop where
  one_le_K : 1 ≤ K
  q_pos : 0 < q
  log_gt : 1 < Real.log x
  logLog_pos : 0 < logLog x
  layout : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * logLog x
  small : ∀ a : ℝ, a ≤ 19 / 100 → ∀ p ∈ band x a, ∀ i, (p : ℝ) ≤ x ^ u i
  norm_pos : 0 < 𝒩
  rest_le : ∀ S ∈ clusterSets K (inertPerCluster K CN x), ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 →
    |monoRest q cw K x u v B S h| ≤ 𝒩
