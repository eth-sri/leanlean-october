module

public import PottsDiscontinuity.RC.Colouring
public import PottsDiscontinuity.Frozen.Defs.DiagonalSite

/-! # The two-point function of the free state -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

variable (P : Param)

/-- The probability of a connection in the free state. -/
noncomputable def pr (x y : ℤ × ℤ) : ℝ := (state P lat false).toMeasure.real {ω | (graph lat ω).Reachable x y}

variable {P} {x y z : ℤ × ℤ}

theorem isUpperSet_reachable : IsUpperSet {ω | (graph lat ω).Reachable x y} := fun _ _ h => .mono (graph_mono h)

theorem pr_le_one : pr P x y ≤ 1 := measureReal_le_one

theorem pr_symm : pr P x y = pr P y x := congrArg _ (Set.ext fun _ => ⟨.symm, .symm⟩)

/-- Invariance under the symmetries of the lattice. -/
theorem pr_iso (e : squareLattice ≃g squareLattice) : pr P (e x) (e y) = pr P x y := by
  have hs : Measurable fun ω : Bond → Bool => ω ∘ e.mapEdgeSet := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hl (a : Bond) : lat (e.mapEdgeSet a) = (lat a).map e.toEquiv := rfl
  have h := map_measureReal_apply (μ := (state P lat false).toMeasure) hs (isOpen_reachable (s := lat) x y).measurableSet
  rw [map_state hl] at h
  exact (congrArg _ (Set.ext fun ω => (reachable_symm hl ω x y).symm)).trans h.symm

/-- Positive association. -/
theorem pr_mul_le : pr P x y * pr P y z ≤ pr P x z :=
  (state_fkg isUpperSet_reachable (isOpen_reachable x y) isUpperSet_reachable (isOpen_reachable y z)).trans
    (measureReal_mono fun _ h => h.1.trans h.2)

theorem pr_pos (h : squareLattice.Adj x y) : 0 < pr P x y := by
  let e : Bond := ⟨s(x, y), h⟩
  refine lt_of_lt_of_le ?_ (vol_le_state {e} isUpperSet_reachable (isOpen_reachable x y))
  rw [law_real (isOpen_reachable x y).measurableSet]
  refine div_pos (mass_pos (fun _ => true) (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, ?_, rfl⟩, h.ne⟩))) mass_univ_pos
  exact Subtype.val_injective.extend_apply (fun _ => true) _ (⟨e, mem_singleton_self e⟩ : ({e} : Finset Bond))

/-- The probability of a connection along the diagonal. -/
noncomputable def dg (P : Param) (n : ℕ) : ℝ := pr P (0, 0) (n, n)

theorem dg_mul_le (m n : ℕ) : dg P m * dg P n ≤ dg P (m + n) := by
  have h := pr_iso (P := P) (x := (0, 0)) (y := (n, n)) (transl (m, m))
  rw [dg, dg, ← h]
  convert pr_mul_le (P := P) (x := (0, 0)) (y := ((m : ℤ), (m : ℤ))) (z := transl (m, m) (n, n)) using 2
  · simp [transl]
  · simp [dg, transl, add_comm]

theorem dg_pos (n : ℕ) : 0 < dg P n := by
  induction n with
  | zero => exact ENNReal.toReal_pos (by simp) (measure_ne_top _ _)
  | succ n ih =>
    have h : 0 < dg P 1 := (mul_pos (pr_pos (y := (1, 0)) (by simp [squareLattice])) (pr_pos (by simp [squareLattice]))).trans_le pr_mul_le
    exact (mul_pos ih h).trans_le (dg_mul_le n 1)

/-- The inverse correlation length exists. -/
theorem exists_rate : ∃ ξ, Tendsto (fun n : ℕ => -Real.log (pr P (0, 0) (diagonalSite n)) / n) atTop (𝓝 ξ) := by
  have hs : Subadditive fun n => -Real.log (dg P n) := fun m n => by
    rw [← neg_add, ← Real.log_mul (dg_pos m).ne' (dg_pos n).ne']
    exact neg_le_neg (Real.log_le_log (mul_pos (dg_pos m) (dg_pos n)) (dg_mul_le m n))
  have h := hs.tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (neg_nonneg.2 (Real.log_nonpos (dg_pos n).le pr_le_one)) n.cast_nonneg⟩
  have h₂ := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨_, ((h.comp (Nat.tendsto_div_const_atTop two_ne_zero)).mul h₂).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h₃ : ⌊(1 / 2 : ℝ) * n⌋₊ = n / 2 := by rw [one_div, inv_mul_eq_div]; exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 2
  have h₄ : ((n / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.div_pos hn two_pos).ne'
  simp only [comp_apply, h₃]
  exact div_mul_div_cancel₀ h₄

end PottsDiscontinuity.RC
