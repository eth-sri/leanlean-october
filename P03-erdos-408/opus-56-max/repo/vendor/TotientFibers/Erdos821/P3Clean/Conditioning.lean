module

public import Erdos821.P3Clean.Damping
public import Erdos821.P3Clean.SmallFibres
public import Erdos821.Leaves.Damped

/-! The Cauchy estimate for a small-conditioning map, with its fibre count explicit. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

theorem conditioning_normSq_bound {α β } [Fintype β]
    (s) (projection : α → β) (u : β → ℂ) (C)
    (hC : ∀ d, ‖u d‖ ^ 2 * ((s.filter (fun a => projection a = d)).card : ℝ) ≤ C)
    (f : α → ℂ) :
    ∑ d : β, ‖u d * ∑ a ∈ s.filter (fun a => projection a = d), f a‖ ^ 2 ≤
      C * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ d : β, C * ∑ a ∈ s.filter (fun a => projection a = d), ‖f a‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul, mul_pow]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (by
              calc
                _ ≤ _ := (sq_le_sq₀ (norm_nonneg _)
                  (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr (norm_sum_le _ _)
                _ ≤ _ := by
                  simpa using Finset.sum_mul_sq_le_sq_mul_sq ({a ∈ s | projection a = d}) (fun _ => 1) (fun a => ‖f a‖)) (sq_nonneg _)
        _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hC d)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise s projection (fun a => ‖f a‖ ^ 2)

variable (F : FixedData)

theorem small_prefix_multiplier_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (g : P.Group) (J : ℕ)
      (y : (p : P.Prime g) → ZMod p.val) (d : Fin J → P.Prime g),
      F.vMin ≤ P.V g →
        P.V g ^ (-(F.ell : ℤ)) * (smallPrefixFibre J F.ell y d).card *
          F.q ^ ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card -
            ((J + F.ell : ℕ) : ℝ)) ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (M z : ℕ) (V : ℝ), M ≤ z → F.vMin ≤ V → V ^ (-(F.ell : ℤ)) * ((z - M + F.ell).descFactorial F.ell : ℝ) * F.q ^ ((z : ℝ) - (M : ℝ)) ≤ C by
      obtain ⟨C, hC, hbound⟩ :=
        damped_factorial_bound F.q F.vMin F.q_pos F.q_lt F.vMin_pos F.ell
      refine ⟨C, hC, ?_⟩
      intro M z V hMz hV
      rw [← Nat.cast_sub hMz]
      exact (mul_le_mul_of_nonneg_left (by
          apply Real.rpow_le_rpow_of_exponent_ge F.q_pos F.q_lt.le
          simp)
        (mul_nonneg (zpow_nonneg (F.vMin_pos.trans_le hV).le _) (Nat.cast_nonneg _))).trans
        (hbound F.ell _ V le_rfl hV)
  refine ⟨C, hC, ?_⟩
  intro P g J y d hV
  by_cases hs : (smallPrefixFibre J F.ell y d).Nonempty
  · obtain ⟨hd, hy, hz⟩ := show Function.Injective d ∧ (∀ j, y (d j) = 0) ∧ J + F.ell ≤ (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card by
      classical
      obtain ⟨a, ha⟩ := hs
      obtain ⟨hinj, hzero, hprefix⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        grind
      · grind
      · rw [← show (Finset.univ.image a).card = J + F.ell by
            rw [Finset.card_image_of_injective _ hinj]
            simp]
        apply Finset.card_le_card
        intro p hp
        grind
    have hc := by
        classical
        let Z := Finset.univ.filter (fun p : P.Prime g => y p = 0)
        let D := Finset.univ.image d
        let B := Z \ D
        have hDZ : D ⊆ Z := by
          grind
        have hD : D.card = J := by
          rw [Finset.card_image_of_injective _ hd]
          simp
        let suffix : {a // a ∈ smallPrefixFibre J F.ell y d} → Fin F.ell ↪ {p // p ∈ B} :=
          fun a => {
            toFun := fun i => ⟨a.val (Fin.natAdd J i), by
              obtain ⟨ha, hzero, hprefix⟩ := (Finset.mem_filter.mp a.property).2
              apply Finset.mem_sdiff.mpr
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
              intro hp
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
              have heq : Fin.castAdd F.ell j = Fin.natAdd J i := ha ((hprefix j).trans hj)
              have hv := congrArg Fin.val heq
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              omega⟩
            inj' := by
              intro i j hij
              obtain ⟨ha, _, _⟩ := (Finset.mem_filter.mp a.property).2
              grind
          }
        have hc := Fintype.card_le_of_injective suffix (by
            intro a b hab
            apply Subtype.ext
            funext i
            refine Fin.addCases (fun j => ((((Finset.mem_filter.mp a.property).2).2.2 j).trans (((Finset.mem_filter.mp b.property).2).2.2 j).symm)) (fun j => (congrArg Subtype.val (congrArg (fun f : Fin F.ell ↪ {p // p ∈ B} => f j) hab))) i

            )
        simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, show B.card = Z.card - J by grind] using hc
    have heq : (Finset.univ.filter (fun p => y p = 0)).card - J =
        (Finset.univ.filter (fun p => y p = 0)).card - (J + F.ell) + F.ell := by
      omega
    rw [heq] at hc
    have hcast : (smallPrefixFibre J F.ell y d).card ≤
        (((Finset.univ.filter (fun p => y p = 0)).card -
          (J + F.ell) + F.ell).descFactorial F.ell : ℝ) := by exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcast (zpow_nonneg (F.vMin_pos.trans_le hV).le _))
      (Real.rpow_nonneg F.q_pos.le _)).trans (hbound _ _ _ hz hV)
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] using hC.le

def normalizedSmallCoefficient (J) (V) (z : ℕ)  :=
  Real.sqrt (V ^ (-(F.ell : ℤ)) * F.q ^ (z - ((J + F.ell : ℕ) : ℝ)))
