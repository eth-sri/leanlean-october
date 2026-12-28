module

public import Chazelle.Auto
public import Chazelle.Core.GranSize
public import Chazelle.Core.FactsL23
public import Chazelle.Core.FactsInterior
public import Chazelle.Core.UpPhaseGran
public import Chazelle.Core.SpecMerge

/-!
# WP-F merge assembly, part 1: mathematics

* weights are at most the size of the model (`weight_le_size`), so a semigranular family is
  `min γ size`-semigranular (`semigranular_min`); the size is at most the walk length;
* the degree of a normal form is the largest length of the chord lists of its regions
  (`degLe_of_lens`, `lens_of_degLe`);
* Lemma 2.3 bounds the chord count of a canonical normal form of a chain model
  (`nChords_le_canonical`);
* `Nat.clog` arithmetic for the cost bound.
-/

namespace Chazelle.Core.MergeAsm

@[expose] public section

open Set

/-! ## Weights and sizes -/

variable {M : Model} {F : Set (Set Point)} {γ d D a b : ℕ} {C : Chain} {Q : Polygon} {N : NF}

theorem arcWt_le_size (M : Model) (a b : ℝ) : M.arcWt a b ≤ M.size := by
  refine Set.ncard_le_ncard ?_ (auto (Set.finite_lt_nat M.W.n).subset)
  grind

theorem weight_le_size (M : Model) (F : Set (Set Point)) (U : Set Point) :
    M.weight F U ≤ M.size := by
  refine csSup_le' ?_
  rintro _ ⟨ab, -, rfl⟩
  exact arcWt_le_size M _ _

/-- A `γ`-semigranular family is `min γ size`-semigranular. -/
theorem semigranular_min (h : M.Semigranular F γ) :
    M.Semigranular F (min γ M.size) :=
  fun U hU => le_min (h U hU) (weight_le_size M F U)

theorem size_le_n (M : Model) : M.size ≤ M.W.n := by
  calc {p : ℕ | p < M.W.n ∧ M.counted p}.ncard ≤ (Set.Iio M.W.n).ncard :=
        auto Set.ncard_le_ncard _ (Set.finite_Iio _)
    _ = M.W.n := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]

theorem chainModel_n (C : Chain) : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n _

/-- The size of a chain model: its `2 m` tour edges. -/
theorem chainModel_size (C : Chain) : C.model.size = 2 * C.m := by
  unfold Model.size
  rw [show {p : ℕ | p < C.model.W.n ∧ C.model.counted p} =
      ((Finset.Ico 6 (2 * C.m + 6) : Finset ℕ)) by
      grind [chainModel_n, Chain.model], Set.ncard_coe_finset, Nat.card_Ico]
  omega

/-- A `(γ + 1)`-semigranular family of a chain model is `(min γ (2 m) + 1)`-semigranular. -/
theorem semigranular_min_chain'
    (h : C.model.Semigranular F (γ + 1)) :
    C.model.Semigranular F (min γ (2 * C.m) + 1) := by
  refine Model.Semigranular.mono _ (semigranular_min h) ?_
  rw [chainModel_size]
  omega

/-! ## Degrees of normal forms -/

section
variable (hN : M.IsNF Q N)
include hN

/-- **The degree bound from the chord lists** of the regions. -/
theorem degLe_of_lens
    (h : ∀ r, r < N.nRegions → (N.region r).chords.length ≤ d) : M.DegLe (N.F M Q) d := by
  obtain ⟨-, -, -, reg, hRC, -, -, hRO, -⟩ := id hN
  intro U hU
  obtain ⟨r, hr, rfl⟩ := hRC.2.2 U hU
  rw [auto Gran.deg_region]
  grind

/-- **The chord lists from the degree bound.** -/
theorem lens_of_degLe
    (h : M.DegLe (N.F M Q) d) : ∀ r, r < N.nRegions → (N.region r).chords.length ≤ d := by
  obtain ⟨-, -, -, reg, hRC, -, -, hRO, -⟩ := id hN
  intro r hr
  rw [← auto Gran.deg_region]
  exact h _ (hRC.1 r hr)

end

/-! ## Lemma 2.3 -/

/-- **Chord count of a canonical normal form** of a chain model (Lemma 2.3, with its constant
`c`). -/
theorem nChords_le_canonical {c : ℕ → ℕ} (hc : ∀ (M : Model) (Q : Polygon) (F : Set (Set Point))
      (γ D : ℕ), M.GoodModel → M.ChordFamily Q F → M.DegLe F D → M.Granular F γ →
        F.ncard * (γ + 1) ≤ c D * (M.size + 1))
 (hP : C.P.Simple)
    (hN : IsCanonicalNF C.model Q N γ D) : N.nChords ≤ c D * (2 * C.m + 8) := by
  obtain ⟨hnf, hdeg, hgr, -⟩ := hN
  have h := hc _ Q _ γ D (auto Or.inl) hnf.1 hdeg hgr
  rw [Gran.ncard_F hnf] at h
  have hs := size_le_n C.model
  rw [chainModel_n] at hs
  calc N.nChords ≤ N.nChords * (γ + 1) := by grind
    _ ≤ c D * (C.model.size + 1) := h
    _ ≤ c D * (2 * C.m + 8) := auto Nat.mul_le_mul_left

/-! ## `Nat.clog` arithmetic -/

theorem clog_mono (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  Nat.clog_mono_right 2 h

/-- `⌈log₂ (a b)⌉ ≤ ⌈log₂ a⌉ + ⌈log₂ b⌉`. -/
theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (auto Nat.le_pow_clog _ a) (auto Nat.le_pow_clog _ b)

theorem clog_le_self (a : ℕ) : Nat.clog 2 a ≤ a := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_two_pow_self).le

/-- `⌈log₂ (a b)⌉ ≤ a + ⌈log₂ b⌉`. -/
theorem clog_mul_le' (a b : ℕ) : Nat.clog 2 (a * b) ≤ a + Nat.clog 2 b :=
  (clog_mul_le a b).trans (by grind [clog_le_self])
