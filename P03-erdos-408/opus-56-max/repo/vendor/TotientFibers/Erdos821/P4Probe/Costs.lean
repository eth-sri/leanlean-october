module

public import Erdos821.P4Probe.Family
public import Erdos821.P4Char.Basic
public import Mathlib.Algebra.Order.Star.Real

public section

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

section
variable {P : PrimeGroups} {J ell m : ℕ}

lemma selectedKernel_bound (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side) (Q) (h ξ : ℝ)
    (hξ : 0 < ξ) (D X) :
    ‖selectedKernel ν block side Q h ξ D X‖ ≤ (Q : ℝ) ^ 2 / ξ := by
  let v := selectedCellMass ν block side h (Blueprint.Analytic.cell h X)
  unfold selectedKernel
  dsimp only
  split_ifs with hc
  · have hv := hξ.trans_le hc.2
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ _ :=
              norm_sum_le _ _
            _ ≤ ∑ _χ ∈ Blueprint.Analytic.primitiveCharacters Q, 1 := by
              apply Finset.sum_le_sum
              intro χ _
              rw [norm_mul, norm_star]
              simpa using mul_le_mul (Erdos821.P4Char.norm_part Q χ D)
                (Erdos821.P4Char.norm_part Q χ X) (norm_nonneg _) (by norm_num)
            _ ≤ Q ^ 2 := by
              simpa using (Nat.cast_le (α := ℝ)).mpr (Erdos821.P4Char.count_part Q)) (inv_nonneg.mpr hv.le)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (inv_le_inv₀ hv hξ |>.mpr hc.2) (sq_nonneg _)
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

lemma signedPattern_bound (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q) (h ξ : ℝ) (hξ : 0 < ξ)
    (c : ProbeChoice P m block) (a b : P.BigLabels (J + ell)) (u : P.BigAux J) :
    ‖(signedPattern hj block Q h ξ c).coefficient a b u‖ ≤
      ((Q : ℝ) ^ 2 / ξ) ^ 2 := by
  dsimp [signedPattern]
  rw [norm_mul, norm_mul, norm_neg, norm_pow]
  simpa [pow_two] using mul_le_mul
    (selectedKernel_bound _ block false Q h ξ hξ _ _)
    (selectedKernel_bound _ block true Q h ξ hξ _ _)
    (norm_nonneg _) (by positivity)

end

lemma sSup_range_le_nonneg {α : Type*} (f : α → ℝ) (C)
    (hC : 0 ≤ C) (hf : ∀ a, f a ≤ C) : sSup (Set.range f) ≤ C := by
  rcases (Set.range f).eq_empty_or_nonempty with he | hn
  · simp [he, hC]
  · exact csSup_le hn (by grind)

lemma probeFamily_patternMass_le (F) (P) (J m)
    (hj : m ≤ J) (block) (Q) (h ξ : ℝ) (hξ : 0 < ξ) :
    ((probeFamily F P J m hj block Q h ξ).model 1 0).patternMass ≤
      (2 ^ (m * Fintype.card P.BigGroup) + 1) *
        max 1 ((Q ^ 2 / ξ) ^ 2) := by
  let C : ℝ := max 1 (((Q : ℝ) ^ 2 / ξ) ^ 2)
  have hC : 0 ≤ C := by positivity
  have hp (v : Fin (probeFamily F P J m hj block Q h ξ).count)
      (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
      ‖((probeFamily F P J m hj block Q h ξ).pattern v).coefficient a b u‖ ≤ C := by
    dsimp [probeFamily]
    split
    · simp only [rawPattern, norm_one]
      exact le_max_left ..
    grind [signedPattern_bound]
  calc
    _ ≤ ∑ _v : Fin (probeFamily F P J m hj block Q h ξ).count, C := by
      apply Finset.sum_le_sum
      intro v _
      exact sSup_range_le_nonneg _ C hC (fun z => hp v z.1 z.2.1 z.2.2)
    _ = (probeFamily F P J m hj block Q h ξ).count * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by
        simpa [probeFamily, Fintype.card_option] using
          Nat.add_le_add_right (by
              calc
                _ ≤ _ := Fintype.card_subtype_le _
                _ = _ := by simp [Fintype.card_pi, ← pow_mul]) 1)) hC
