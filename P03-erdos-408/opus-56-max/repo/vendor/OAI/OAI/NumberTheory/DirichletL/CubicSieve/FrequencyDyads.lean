module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualShell

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss

noncomputable section

local notation "O" => ActualEisensteinCubic.O

def frequencyDyad (j)  :=
  (elementRange (2 ^j)).filter (fun h => Nat.clog 2 (Ideal.absNorm (Ideal.span {h})) = j)

lemma mem_frequencyDyad (h : O) (j) :
    h ∈ frequencyDyad j ↔ h ≠ 0 ∧ Nat.clog 2 (Ideal.absNorm (Ideal.span {h})) = j := by
  simp only [frequencyDyad, Finset.mem_filter, mem_elementRange]
  constructor
  · grind
  · rintro ⟨hh, hj⟩
    refine ⟨⟨hh, ?_⟩, hj⟩
    have hu := Nat.le_pow_clog (by norm_num : 1 < 2) (Ideal.absNorm (Ideal.span {h}))
    rw [hj] at hu
    exact_mod_cast hu

lemma frequencyDyad_bounds (j) (h : O) (hh : h ∈ frequencyDyad j) :
    h ≠ 0 ∧ 2 ^j / 2 ≤ (Ideal.absNorm (Ideal.span {h}) : ℝ) ∧
      Ideal.absNorm (Ideal.span {h}) ≤ (2 : ℝ)^j := by
  obtain ⟨hn, hj⟩ := (mem_frequencyDyad h j).mp hh
  have hu := Nat.le_pow_clog (by norm_num : 1 < 2) (Ideal.absNorm (Ideal.span {h}))
  have hl := two_pow_clog_le_double _ (Nat.one_le_iff_ne_zero.mpr (by exact Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hn)))
  rw [hj] at hu hl
  refine ⟨hn, ?_, by exact_mod_cast hu⟩
  have hr : 2^j ≤ 2 * (Ideal.absNorm (Ideal.span {h}) : ℝ) := by exact_mod_cast hl
  linarith

def frequencyDyadicEquiv : {h : O // h ≠ 0} ≃ Σ j : ℕ, frequencyDyad j where
  toFun h := ⟨Nat.clog 2 (Ideal.absNorm (Ideal.span {h.val})),
    ⟨h.val, (mem_frequencyDyad _ _).mpr ⟨h.property, rfl⟩⟩⟩
  invFun h := ⟨h.2.val, ((mem_frequencyDyad _ _).mp h.2.property).1⟩
  left_inv h := by simp
  right_inv h := by
    rcases h with ⟨j, h, hh⟩
    have hj := ((mem_frequencyDyad h j).mp hh).2
    dsimp only
    subst j
    rfl
