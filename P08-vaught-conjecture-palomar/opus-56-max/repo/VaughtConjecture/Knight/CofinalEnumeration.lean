/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Rank

/-! # Cofinal enumeration of countable limits

The `ℕ`-indexed cofinal-sequence machinery for countable limit ordinals — enumeration below
`ω₁`, running maxima, cofinality, and its descent to block levels.  Extracted from
`LimitRankSupply.lean` so that the rank spine (intrinsic termination, the canonical stop
witness, the canonical tower) can assemble countable limits without the receipt cone. -/

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower

universe w

/-! ### An `ℕ`-indexed cofinal sequence in a countable limit ordinal -/

/-- **Enumeration of a countable ordinal**: below `ω₁`, the ordinals `< γ` are the range
of an `ℕ`-indexed sequence (surjective enumeration of `Set.Iio γ`; countable choice
only). -/
theorem exists_nat_enum_lt {γ} (hγ₁ : γ < (Cardinal.aleph 1).ord)
    (h0 : 0 < γ) :
    ∃ g : ℕ → Ordinal.{0}, (∀ n, g n < γ) ∧ ∀ ξ, ξ < γ → ∃ n, g n = ξ := by
  have := Cardinal.mk_le_aleph0_iff.mp (by
    rw [Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_le_aleph0.mpr (Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hγ₁)))
  have : Nonempty (Set.Iio γ) := by aesop
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set.Iio γ)
  refine ⟨fun n => (f n).1, by grind, fun ξ hξ => ?_⟩
  obtain := hf ⟨ξ, hξ⟩
  grind

/-- The running-maxima cofinal sequence over an enumeration `g`, with DEFINITIONAL base
`β` (`cofSeq β g 0` reduces to `β`, so the recursion state at index `0` is the base
model with no stage transport — the `succLadder`/`omegaLadder` discipline of
`Knight/ReceiptSupply.lean`). -/
noncomputable def cofSeq (β : Ordinal.{0}) (g : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => β
  | n + 1 => max (cofSeq β g n) (g n)

theorem cofSeq_le_succ (β g n) :
    cofSeq β g n ≤ cofSeq β g (n + 1) :=
  le_max_left ..

theorem cofSeq_monotone (β g) :
    Monotone (cofSeq β g) :=
  monotone_nat_of_le_succ (cofSeq_le_succ β g)

theorem cofSeq_lt {β γ} (hβ : β < γ) {g}
    (hg : ∀ n, g n < γ) (n) : cofSeq β g n < γ := by
  induction n with
  | zero => assumption
  | succ n ih => exact max_lt ih (hg n)

/-- **Cofinality of the running maxima in a limit**: every `ξ < γ` is strictly below
some `cofSeq β g n` — the successor `ξ + 1` is again `< γ` (limit), hence enumerated,
hence dominated by the next running maximum. -/
theorem lt_cofSeq {β γ} (hlim : Order.IsSuccLimit γ)
    {g} (hg : ∀ ξ, ξ < γ → ∃ n, g n = ξ) {ξ}
    (hξ : ξ < γ) : ∃ n, ξ < cofSeq β g n := by
  obtain ⟨n, hn⟩ := hg _ (by
    have := hlim.succ_lt hξ
    assumption)
  exact ⟨n + 1, by simp_all [cofSeq]⟩

/-- **Cofinality descends to the block levels**: the levels `blockLevel ξ = ω + ω·ξ` of
a sequence cofinal in the limit `γ` are cofinal in `blockLevel γ` (the computation of
`exists_add_mul_natCast_lt`, at an arbitrary cofinal family). -/
theorem exists_lt_blockStage_of_cofinal {γ} (hlim : Order.IsSuccLimit γ)
    {c : ℕ → Ordinal.{0}} (hcof : ∀ ξ, ξ < γ → ∃ n, ξ < c n) {ξ'}
    (hξ' : ξ' < (blockStage γ).1) : ∃ n, ξ' < (blockStage (c n)).1 := by
  by_cases h0 : ξ' < Ordinal.omega0
  · exact ⟨0, h0.trans_le (le_add_right le_rfl)⟩
  rw [not_lt] at h0
  have hsub :=
    Ordinal.add_sub_cancel_of_le h0
  obtain ⟨x, hx, hltx⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit hlim).mp (by
    rw [← hsub] at hξ'
    exact (add_lt_add_iff_left _).mp hξ')
  obtain ⟨n, hn⟩ := hcof x hx
  refine ⟨n, ?_⟩
  rw [← hsub]
  exact (add_lt_add_iff_left _).mpr (hltx.trans_le (mul_le_mul_right hn.le Ordinal.omega0))

end VaughtConjecture.Knight
