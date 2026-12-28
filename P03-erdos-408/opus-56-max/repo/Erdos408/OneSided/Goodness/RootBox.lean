module

public import Erdos408.OneSided.RootResidue
public import Erdos408.OneSided.Pairing.Endpoint

/-!
# Root ratios in a box under a linear congruence

The counting input of `eventually_badMass_le` (`blueprint/one_sided_type_ii.md` §14). The
root residues (`RootResidue.lean`) count the positions of the box
`[U, 16U] × [V, 2V]` whose root ratio `r = c/u` lies in an interval and whose root matrix
`g = (u c; v d)` has a prescribed residue mod a squarefree `S`.

* For a unimodular pair `(l, m)` over a finite ring `R`, at most `|R|²` matrices of
  `SL₂(R)` have `l u + m c = 0`: the first row is a multiple `s (-m, l)` with `s` a unit,
  and the second row is then fixed by `x d - y v`, where `x l + y m = 1`.
* Summing the root count over these residues, with `c₂ / |SL₂(ℤ/S)| = σ(S)/S³` and
  `|σ(S)| ≤ 2`, gives at most `30 UV |I| / S` up to the root-residue error, for every
  interval `I` (closed intervals by a limit). The positions on the upper faces
  `u = 16U` or `v = 2V` are counted trivially.
* `card_cong_le`: the positions with `G ∣ u` and `a ∣ z c + (k - ⌊z r⌋) u`, for
  squarefree `G a` and `(z, a) = 1`, have at most `90 UV |I| / (G a)` ratios in `I`, up to
  `3|z|` errors. On each piece of `I` where `⌊|z| r⌋` is constant the floor `⌊z r⌋` takes at
  most three values, and for each the condition is a unimodular congruence mod `G a` (CRT).
-/

@[expose] public section

namespace Erdos408.OneSided

open Finset

/-! ### Root ratios in the box -/

/-! ### Unimodular congruences in `SL₂` -/

/-- The box `[U, 16U] × [V, 2V]` of primitive positions. -/
noncomputable def rootBox (U V : ℝ)  :=
  (Icc ⌈U⌉₊ ⌊16 * U⌋₊ ×ˢ Icc ⌈V⌉₊ ⌊2 * V⌋₊).filter fun P => Nat.Coprime P.1 P.2

/-- The positions are the box at `U = d₀ Y H_m`, `V = H_n`. -/
theorem positions_eq_rootBox {K : ℕ} (d : Data K) (Y d₀) :
    positions d Y d₀ = rootBox (d₀ * Y * d.Hm) d.Hn :=
  rfl

section
variable (P : ℕ × ℕ)

/-- The root ratio is `c / u` with `c = rootC u v`. -/
theorem rootRatio_eq : rootRatio P = rootC P.1 P.2 / P.1 :=
  rfl

/-- `r ≥ 0`. -/
theorem rootRatio_nonneg : 0 ≤ rootRatio P := by
  rw [rootRatio_eq]
  positivity

end

/-- `r < 1` for `u > 0`, since `c < u`. -/
theorem rootRatio_lt_one {P } (hP : 0 < P.1) : rootRatio P < 1 := by
  rw [rootRatio_eq, div_lt_one (by exact_mod_cast hP)]
  exact_mod_cast RootResidue.rootC_lt hP P.2

/-- A position of the box has `U ≤ u ≤ 16U` and `V ≤ v ≤ 2V`, and is primitive. -/
theorem mem_rootBox_bounds {U V } (hU : 0 ≤ U) (hV : 0 ≤ V) {P }
    (hP : P ∈ rootBox U V) :
    U ≤ P.1 ∧ P.1 ≤ 16 * U ∧ V ≤ P.2 ∧ P.2 ≤ 2 * V ∧ Nat.Coprime P.1 P.2 := by
  unfold rootBox at hP
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hP
  exact ⟨Nat.ceil_le.1 hP.1.1.1, (Nat.le_floor_iff (by positivity)).1 hP.1.1.2,
    Nat.ceil_le.1 hP.1.2.1, (Nat.le_floor_iff (by positivity)).1 hP.1.2.2, hP.2⟩

/-! ### The congruences of a joint count -/

/-- CRT: for coprime `G, a` and `(z, a) = 1`, the conditions `G ∣ u` and `a ∣ z c + z₁ u`
imply a unimodular congruence `l u + m c = 0` mod `G a`. With `e G + f a = 1`, take
`l = f a + z₁ e G`, `m = z e G`, `x = f a` and `y = z' e G`, where `z' z ≡ 1 (mod a)`. -/
theorem exists_unimodular_of_dvd {G a } (hGa : Nat.Coprime G a) {z : ℤ}
    (hz : IsCoprime z (a : ℤ)) (z₁ : ℤ) :
    ∃ l m x y : ZMod (G * a), x * l + y * m = 1 ∧ ∀ u c : ℕ, (G : ℤ) ∣ u →
      (a : ℤ) ∣ z * c + z₁ * u → l * u + m * c = 0 := by
  obtain ⟨e, f, hef⟩ := Nat.isCoprime_iff_coprime.2 hGa
  obtain ⟨z', w, hzw⟩ := hz
  have hGa0 : G * (a : ZMod (G * a)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have h₁ : (e : ZMod (G * a)) * G + f * a = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (G * a)) hef
    push_cast at this
    exact this
  have h₂ : (z' : ZMod (G * a)) * z + w * a = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (G * a)) hzw
    push_cast at this
    exact this
  refine ⟨f * a + z₁ * e * G, z * e * G, f * a, z' * e * G, ?_, fun u c hu hc => ?_⟩
  · grind
  · obtain ⟨t, ht⟩ := hu
    obtain ⟨t', ht'⟩ := hc
    have hu' : (u : ZMod (G * a)) = G * t := by
      have := congrArg (Int.cast : ℤ → ZMod (G * a)) ht
      push_cast at this
      exact this
    have hc' : (z : ZMod (G * a)) * c + z₁ * u = a * t' := by
      have := congrArg (Int.cast : ℤ → ZMod (G * a)) ht'
      push_cast at this
      exact this
    grind
