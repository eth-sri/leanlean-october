module

public import Erdos408.OneSided.Moment.Reindex
public import Erdos408.OneSided.Moment.RootReplacement.Lines

/-!
# Root equidistribution for functions of the lines

RR4 of `blueprint/one_sided_type_ii.md` §15, combined with RR5. The integer roots of a box
are the primitive `(u, v)` with `u/U ∈ [a₁, b₁)`, `v/V ∈ [a₂, b₂)` and `c/u ∈ [a₃, b₃)`,
`c = rootC u v` (`boxRoots`). For a function `G` of the lines at a set `P` of band primes,
`S = ∏_{p ∈ P} p`,

`|∑_{P₀ ∈ box} G(ℓ(P₀)) - c₂ U V |box| 𝔼_ℓ G| ≤ ‖G‖_∞ S⁶ · C₀ U V min(U, V)^{-1/5}`.

The lines `ℓ(P₀)_p = [(c, -u)]_p` are the kernel lines of the root matrix `g = (u c; v d)`
modulo `S`. Sort the roots by `g mod S ∈ SL₂(ℤ/S)` and apply `abs_rootCount_sub_le` to each
class: the main terms add up to `c₂ U V |box|` times the average over `SL₂(ℤ/S)`, which is the
independent line average by RR5; the errors add up to at most `|SL₂(ℤ/S)| ≤ S⁴` times one
root-count error.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Finset

variable {K : ℕ}

/-- The integer roots of a box: the primitive `(u, v)` with `u/U ∈ [a₁, b₁)`,
`v/V ∈ [a₂, b₂)` and `c/u ∈ [a₃, b₃)`, the set counted by `rootCount`. -/
def boxRoots (U V a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Finset (ℕ × ℕ) :=
  (Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊).filter fun P =>
    Nat.Coprime P.1 P.2 ∧ (P.1 : ℝ) < b₁ * U ∧ (P.2 : ℝ) < b₂ * V ∧
      a₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < b₃

/-- Root equidistribution with the constant `C₀`: for every box of `[1, 16] × [1, 2] × [0, 1]`
at scales `U, V ≥ 2`, and every function `G` of the lines at a set `P` of band primes,
bounded by `M`, the sum of `G(ℓ(P₀))` over the roots of the box is
`c₂ U V |box| 𝔼_ℓ G` up to `M S⁶ C₀ U V min(U, V)^{-1/5}`, `S = ∏_{p ∈ P} p`. -/
def RootEquidist (K : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (x : ℝ) (d : Data K) (U V : ℝ), 2 ≤ U → 2 ≤ V →
    ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ, 1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 2 →
      0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
    ∀ P : Finset ℕ, P ⊆ bandPrimes x d → ∀ (G : (ℕ → ℕ) → ℂ) (M : ℝ),
      (∀ ℓ ℓ' : ℕ → ℕ, (∀ p ∈ P, ℓ p = ℓ' p) → G ℓ = G ℓ') → (∀ ℓ, ‖G ℓ‖ ≤ M) →
      ‖∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) -
          ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) *
            lineAverage x d G‖ ≤
        M * (∏ p ∈ P, (p : ℝ)) ^ 6 * (C₀ * U * V * min U V ^ (-(1 / 5 : ℝ)))

/-- The line `[z]_p` depends on `z` only modulo `p`: for `p ∣ S`, the lines of the residues
`(c, -u) mod S` and of `(c, -u)` agree. -/
theorem lineOf_val_eq {S p } [NeZero S] (hp : p ∣ S) (u c : ℕ) :
    lineOf p ((((c : ZMod S).val : ℕ) : ℤ), -(((u : ZMod S).val : ℕ) : ℤ)) =
      lineOf p ((c : ℤ), -(u : ℤ)) := by
  simp only [lineOf, Int.cast_natCast, Int.cast_neg]
  simp only [ZMod.natCast_val, ZMod.cast_natCast hp]
