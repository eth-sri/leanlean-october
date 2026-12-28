module

public import Erdos821.Blueprint.Classical
public import OAI.NumberTheory.PrimeGaps.Main

@[expose] public section

namespace Erdos821.P1

private theorem sum_Icc_eq_fin {α : Type} [AddCommMonoid α] (N) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ i : Fin N, f (i.val + 1) := by
  classical
  let i (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : Fin N :=
    ⟨n - 1, by
      grind⟩
  refine Finset.sum_bij i ?_ ?_ ?_ ?_
  · simp
  · grind
  · intro b hb
    refine ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    grind
  grind

private noncomputable def sieveK  := 3 + (Real.log 2)⁻¹

theorem multiplicative_large_sieve_proof :
    Erdos821.Blueprint.MultiplicativeLargeSieve := by
  classical
  refine ⟨sieveK, ?_, ?_⟩
  · dsimp [sieveK]
    positivity
  · intro N R a
    let b : Fin (N + 1) → ℂ := fun i => if 0 < i.val then a i.val else 0
    have hchar (q : ℕ) (χ : DirichletCharacter ℂ q) :
        ∑ n ∈ Finset.Icc 1 N, a n * χ n =
          OAI.LargePrimeGaps.sequenceCharacterSum b χ := by
      have hseq : OAI.LargePrimeGaps.sequenceCharacterSum b χ =
          ∑ i : Fin N, a (i.val + 1) * χ (i.val + 1) := by
        unfold OAI.LargePrimeGaps.sequenceCharacterSum
        rw [Fin.sum_univ_succ]
        simp [b, Fin.val_succ]
      grind [sum_Icc_eq_fin]
    have hnorm : ∑ i : Fin (N + 1), ‖b i‖ ^ 2 =
        Erdos821.Blueprint.Analytic.sqNorm (Finset.Icc 1 N) a := by
      calc
        _ = _ := Fin.sum_univ_succ _
        _ = _ := by simp [b, Fin.val_succ]
        _ = _ :=
          (sum_Icc_eq_fin N _).symm
        _ = _ := rfl
    have hleft :
        ∑ r : Fin R, (r.val + 1) / Nat.totient (r.val + 1) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (r.val + 1))).filter
            DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2 =
        ∑ r : Fin R, (r.val + 1) / Nat.totient (r.val + 1) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (r.val + 1))).filter
            DirichletCharacter.IsPrimitive,
            ‖OAI.LargePrimeGaps.sequenceCharacterSum b χ‖ ^ 2 := by
      grind
    have hH := show (harmonic (R ^ 2) : ℝ) ≤ sieveK * Real.log (2 * (R : ℝ)) by
        by_cases hR : R = 0
        · simp [hR, sieveK]
        have hRone : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR
        have hlog2 : (0 : ℝ) < Real.log 2 := by positivity
        have hlogx : (0 : ℝ) < Real.log (2 * (R : ℝ)) :=
          Real.log_pos (by nlinarith)
        have hlog2_le : Real.log 2 ≤ Real.log (2 * (R : ℝ)) := by
          apply Real.log_le_log (by norm_num) (by nlinarith)
        have hlogR_le : Real.log R ≤ Real.log (2 * R) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hR) (by nlinarith)
        have hharm := harmonic_le_one_add_log (R ^ 2)
        rw [show Real.log (R ^ 2 : ℕ) = 2 * Real.log R by simp] at hharm
        have hone : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * (R : ℝ)) := by
          calc
            1 ≤ Real.log (2 * (R : ℝ)) / Real.log 2 :=
              (le_div_iff₀ hlog2).2 (by simpa using hlog2_le)
            _ = _ := by ring
        have hK : (Real.log 2)⁻¹ + 2 ≤ sieveK := by
          dsimp [sieveK]
          nlinarith
        nlinarith
    have hRterm : R ^ 2 * harmonic (R ^ 2) ≤
        sieveK * (R ^ 2 * Real.log (2 * R)) := by
      nlinarith
    have hmain := (OAI.LargePrimeGaps.multiplicative_large_sieve R (N + 1) b).trans (mul_le_mul_of_nonneg_right (show (N + 1 : ℕ) + R ^ 2 * harmonic (R ^ 2) ≤ sieveK * (N + 1 + R ^ 2 * Real.log (2 * R)) by
        have hk1 : 1 ≤ sieveK := by
          dsimp [sieveK]
          nlinarith [inv_pos.mpr (show 0 < Real.log 2 by positivity)]
        have hbase : N + 1 ≤ sieveK * (N + 1) := by
          nlinarith
        grind) (by positivity))
    grind
