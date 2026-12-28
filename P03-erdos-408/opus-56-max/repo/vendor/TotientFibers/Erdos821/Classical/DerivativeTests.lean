module

public import Erdos821.Blueprint.Classical
public import OAI.NumberTheory.EgyptianFractions.DiscreteFirstDerivative
public import OAI.NumberTheory.EgyptianFractions.DiscreteSecondDerivative
public import OAI.NumberTheory.EgyptianFractions.SecondDifference
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

/-!
# Elementary derivative tests for exponential sums

This file copies the architect's interface while its Blueprint module is being
merged.  The estimates below use the corresponding discrete proofs in OAI and
translate their natural-indexed sums to the integer interval in the contract.
-/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.Classical.Deriv

section
variable (t : ℝ)

/-- The additive character `e(t) = exp(2πit)`. -/
def e : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

private lemma e_eq_phase :
    e t = OAI.Problem337.ExponentialSum.phase t := by
  unfold e OAI.Problem337.ExponentialSum.phase
  simp

end

private lemma slope_on_unit_interval (f : ℝ → ℝ) (lo hi x)
    (hf : DifferentiableOn ℝ f (Set.Icc lo hi)) (hlo : lo ≤ x) (hhi : x + 1 ≤ hi) :
    ∃ c ∈ Set.Ioo x (x + 1), deriv f c = f (x + 1) - f x := by
  have hsub : Set.Icc x (x + 1) ⊆ Set.Icc lo hi := by
    gcongr
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f (by linarith)
    (hf.continuousOn.mono hsub) (hf.mono (Set.Ioo_subset_Icc_self.trans hsub))
  grind

private lemma expSum_int_Icc_eq_range (a b : ℤ) (N)
    (hN : (b + 1 - a).toNat = N) (z : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc a b, z n =
      ∑ i ∈ Finset.range N, z (a + (i : ℤ)) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map, hN]
  simp

variable {lo hi : ℝ}

section
variable {f : ℝ → ℝ}

section
variable {y : ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) (hy : y ∈ Set.Ioo lo hi)
include hf hy

private lemma contDiffAt_deriv_interior :
    ContDiffAt ℝ 1 (deriv f) y := (hf.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds (by simpa [interior_Icc] using hy)) interior_subset)).derivWithin (by norm_num)

private lemma hasDerivAt_interior :
    HasDerivAt f (deriv f y) y := (hf.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds (by simpa [interior_Icc] using hy)) interior_subset)).differentiableAt (by norm_num) |>.hasDerivAt

private lemma hasDerivAt_deriv_interior :
    HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using ((contDiffAt_deriv_interior hf hy).differentiableAt (by norm_num)).hasDerivAt

end

section
variable (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) {x : ℝ}
include hf

private lemma second_difference_eq_iteratedDeriv
    (hlo : lo ≤ x) (hhi : x + 2 ≤ hi) :
    ∃ d ∈ Set.Ioo x (x + 2),
      f (x + 2) - 2 * f (x + 1) + f x = iteratedDeriv 2 f d := by
  let g : ℝ → ℝ := fun y => f (y + 1) - f y
  have hfc := hf.continuousOn
  have hgd (y : ℝ) (hy : y ∈ Set.Ioo x (x + 1)) :
      HasDerivAt g (deriv f (y + 1) - deriv f y) y := by
    have ht := (hasDerivAt_interior hf (by grind)).comp_add_const y 1
    simpa [g] using ht.fun_sub (hasDerivAt_interior hf (by grind))
  obtain ⟨c, hc, hcg⟩ := exists_deriv_eq_slope g (by linarith)
    (show ContinuousOn g (Set.Icc x (x + 1)) by
        dsimp [g]
        exact (hfc.comp (continuousOn_id.add continuousOn_const) (show ∀ y ∈ Set.Icc x (x + 1), y + 1 ∈ Set.Icc lo hi by grind)).sub
          (hfc.mono (show Set.Icc x (x + 1) ⊆ Set.Icc lo hi by grind))) (by
        intro y hy
        exact (hgd y hy).differentiableAt.differentiableWithinAt)
  have hc0 : c ∈ Set.Ioo lo hi :=
    by grind
  have hc1 : c + 1 ∈ Set.Ioo lo hi :=
    by grind
  have hgc : deriv g c = deriv f (c + 1) - deriv f c := hgd c hc |>.deriv
  have hfirst : f (x + 2) - 2 * f (x + 1) + f x = deriv g c := by
    grind
  have hmapDeriv : Set.Icc c (c + 1) ⊆ Set.Ioo lo hi := by
    grind
  obtain ⟨d, hd, hdd⟩ := exists_deriv_eq_slope (deriv f) (by linarith : c < c + 1)
    (by
        intro y hy
        exact (contDiffAt_deriv_interior hf (hmapDeriv hy)).continuousAt.continuousWithinAt) (by
        intro y hy
        exact (hasDerivAt_deriv_interior hf (hmapDeriv ⟨hy.1.le, hy.2.le⟩)).differentiableAt.differentiableWithinAt)
  have hdd' : deriv (deriv f) d = deriv f (c + 1) - deriv f c := by
    grind
  have hderiv2 := (hasDerivAt_deriv_interior hf (hmapDeriv ⟨hd.1.le, hd.2.le⟩)).deriv
  grind

private lemma second_difference_bounds_of_contDiff {L U }
    (hlo : lo ≤ x) (hhi : x + 2 ≤ hi)
    (hbound : ∀ y ∈ Set.Ioo lo hi, L ≤ iteratedDeriv 2 f y ∧
      iteratedDeriv 2 f y ≤ U) :
    L ≤ f (x + 2) - 2 * f (x + 1) + f x ∧
      f (x + 2) - 2 * f (x + 1) + f x ≤ U := by
  grind [second_difference_eq_iteratedDeriv]

end

end

private lemma discrete_second_derivative_bound_of_contDiff {x lam A }
    {f } (N : ℕ) (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi))
    (hlo : lo ≤ x) (hhi : x + N ≤ hi) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hbound : ∀ y ∈ Set.Ioo lo hi,
      lam ≤ iteratedDeriv 2 f y ∧ iteratedDeriv 2 f y ≤ A * lam) :
    ‖∑ j ∈ Finset.range N,
      OAI.Problem337.ExponentialSum.phase (f (x + (j : ℝ)))‖ ≤
        6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  let g : ℕ → ℝ := fun j => f (x + j)
  let d : ℕ → ℝ := fun j => g (j + 1) - g j
  have hstep (n j : ℕ) (hj : j < N) (hnj : n ∈ Finset.Ico 0 j) :
      lam ≤ d (n + 1) - d n ∧ d (n + 1) - d n ≤ A * lam := by
    have hn2R : (n : ℝ) + 2 ≤ N := by exact_mod_cast by grind
    have hleft : lo ≤ x + (n : ℝ) := by
      linarith
    have hright : x + (n : ℝ) + 2 ≤ hi := by linarith
    have hlocal : lam ≤ f (x + (n : ℝ) + 2) - 2 * f (x + (n : ℝ) + 1) +
          f (x + (n : ℝ)) ∧
        f (x + (n : ℝ) + 2) - 2 * f (x + (n : ℝ) + 1) +
          f (x + (n : ℝ)) ≤ A * lam :=
      by grind [second_difference_bounds_of_contDiff]
    grind
  have hsepBoth : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ d j - d i ∧
      d j - d i ≤ A * lam * ((j : ℝ) - i) := by
    intro i hi j hj hij
    exact OAI.Problem337.discrete_increment_bounds d i j lam (A * lam) hij
      (by
        intro n hn
        have h := hstep n j hj (by
          grind)
        omega)
  have hsep : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ d j - d i := by
    grind
  simpa  using
    OAI.Problem337.ExponentialSum.discrete_second_derivative_sqrt_bound
      g N lam A (d 0) hlam hlam1 hA (by
          intro i hi j hj hij
          by_cases heq : i = j
          · grind
          · have hij' := lt_of_le_of_ne hij heq
            have h := hsep i (Set.mem_Iio.mp hi) j (Set.mem_Iio.mp hj) (le_of_lt hij')
            have hijR : (i : ℝ) < j := by exact_mod_cast hij'
            have hdist : 0 < (j : ℝ) - i := by linarith
            have hpos := mul_pos hlam hdist
            linarith) hsep (by
                intro j hj
                have h := hsepBoth 0 (by omega) j hj (Nat.zero_le j)
                have hupper := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ N by exact_mod_cast hj.le) (mul_nonneg hA hlam.le)
                have hnonneg : 0 ≤ lam * j := by positivity
                grind)

end Erdos821.Classical.Deriv

namespace Erdos821.Blueprint

theorem DerivativeTests_proof : DerivativeTests := ⟨by
    refine ⟨3, by norm_num, ?_⟩
    intro lo hi lam j f hlohi hlam hlam2 hdiff hmono hrange
    let a : ℤ := ⌈lo⌉
    let b : ℤ := ⌊hi⌋
    change ‖∑ n ∈ Finset.Icc a b, Erdos821.Classical.Deriv.e (f n)‖ ≤ 3 / lam
    by_cases hab : a ≤ b
    · by_cases hgap : 1 ≤ b - a
      · let N : ℕ := (b - a - 1).toNat
        have hNcast : N = b - a - 1 := by
          omega
        have hloA : lo ≤ a := by
          dsimp [a]
          exact Int.le_ceil lo
        have hbHi : b ≤ hi := by
          dsimp [b]
          exact Int.floor_le hi
        let g : ℕ → ℝ := fun i => f ((a : ℝ) + i)
        have hunitBounds (i : ℕ) (hiN : i ≤ N) :
            lo ≤ a + i ∧ a + i + 1 ≤ hi := by
          have hikR : (a + i + 1 : ℝ) ≤ b := by
            exact_mod_cast by omega
          push_cast at hikR
          grind
        have hstep (i : ℕ) (hiN : i ≤ N) :
            ∃ c ∈ Set.Ioo ((a : ℝ) + i) ((a : ℝ) + i + 1),
              deriv f c = g (i + 1) - g i := by
          grind [Erdos821.Classical.Deriv.slope_on_unit_interval]
        have hstepI (i : ℕ) (hiN : i ≤ N) :
            ∃ c ∈ Set.Ioo ((a : ℝ) + i) ((a : ℝ) + i + 1),
              deriv f c = g (i + 1) - g i ∧ c ∈ Set.Icc lo hi := by
          grind
        have hgcast (i : ℕ) : g i = f (a + i : ℤ) := by
          dsimp [g]
          simp
        have hinv : 1 ≤ 1 / lam := by
          apply (le_div_iff₀ hlam).2
          linarith
        rw [show ∑ n ∈ Finset.Icc a b, Erdos821.Classical.Deriv.e (f n) = ∑ i ∈ Finset.range (N + 1), OAI.Problem337.ExponentialSum.phase (g i) + OAI.Problem337.ExponentialSum.phase (g _) by
            rw [Erdos821.Classical.Deriv.expSum_int_Icc_eq_range a b _ (show (b + 1 - a).toNat = N + 2 by omega) _,
              show N + 2 = N + 1 + 1 by omega, Finset.sum_range_succ]
            apply congrArg₂ (· + ·)
            · apply Finset.sum_congr rfl
              intro i hi
              rw [Erdos821.Classical.Deriv.e_eq_phase, ← hgcast]
            · rw [Erdos821.Classical.Deriv.e_eq_phase, ← hgcast]]
        calc
          _ ≤ _ := norm_add_le _ _
          _ ≤ 2 / lam + 1 := by
            exact add_le_add (OAI.Problem337.ExponentialSum.first_derivative_sum_bound_either_succ
                  g N lam j hlam (by grind) (by grind) (by
                      rcases hmono with hm | ha
                      · left
                        intro i hi j hj hij
                        by_cases heq : i = j
                        · grind
                        · obtain ⟨ci, hci, hciEq, hciI⟩ := hstepI i (Set.mem_Iic.mp hi)
                          obtain ⟨cj, hcj, hcjEq, hcjI⟩ := hstepI j (Set.mem_Iic.mp hj)
                          have hcast : i + 1 ≤ (j : ℝ) := by
                            exact_mod_cast Nat.succ_le_iff.mpr (lt_of_le_of_ne hij heq)
                          change g (i + 1) - g i ≤ g _ - g j
                          rw [← hciEq, ← hcjEq]
                          exact hm hciI hcjI (by grind)
                      · right
                        intro i hi j hj hij
                        by_cases heq : i = j
                        · grind
                        · obtain ⟨ci, hci, hciEq, hciI⟩ := hstepI i (Set.mem_Iic.mp hi)
                          obtain ⟨cj, hcj, hcjEq, hcjI⟩ := hstepI j (Set.mem_Iic.mp hj)
                          have hcast : i + 1 ≤ (j : ℝ) := by
                            exact_mod_cast Nat.succ_le_iff.mpr (lt_of_le_of_ne hij heq)
                          change g _ - g j ≤ g (i + 1) - g i
                          rw [← hciEq, ← hcjEq]
                          exact ha hciI hcjI (by grind))) (by simp [OAI.Problem337.ExponentialSum.phase_norm])
          _ ≤ 3 / lam := by
            grind
      · rw [show Finset.Icc ⌈lo⌉ ⌊hi⌋ = {⌈lo⌉} by grind, Finset.sum_singleton, show ‖Erdos821.Classical.Deriv.e (f _)‖ = 1 by
            rw [Erdos821.Classical.Deriv.e_eq_phase]
            exact OAI.Problem337.ExponentialSum.phase_norm _]
        have hinv : 1 ≤ 1 / lam := by
          apply (le_div_iff₀ hlam).2
          linarith
        grind
    · rw [show Finset.Icc a b = ∅ by grind, Finset.sum_empty, norm_zero]
      positivity,
    by
        intro C hC
        refine ⟨6 * C + 16, by positivity, ?_⟩
        intro lo hi lam f hlohi hlam hf hbound
        let a : ℤ := ⌈lo⌉
        let b : ℤ := ⌊hi⌋
        change ‖∑ n ∈ Finset.Icc a b, Erdos821.Classical.Deriv.e (f n)‖ ≤
          (6 * C + 16) * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹)
        by_cases hab : a ≤ b
        ·
          let N : ℕ := (b - a).toNat
          have hNReal : (N : ℝ) = b - a := by
            exact_mod_cast by omega
          have hlen : (b + 1 - a).toNat = N + 1 := by
            omega
          let g : ℕ → ℝ := fun i => f (a + i)
          have hgcast (i : ℕ) : g i = f (a + (i : ℤ) : ℤ) := by
            dsimp [g]
            simp
          have hsum :
              ∑ n ∈ Finset.Icc a b, Erdos821.Classical.Deriv.e (f n) =
                ∑ i ∈ Finset.range (N + 1),
                  OAI.Problem337.ExponentialSum.phase (g i) := by
            grind [Erdos821.Classical.Deriv.expSum_int_Icc_eq_range, Erdos821.Classical.Deriv.e_eq_phase]
          have ha : lo ≤ a := by
            dsimp [a]
            exact Int.le_ceil lo
          have hb : b ≤ hi := by
            dsimp [b]
            exact Int.floor_le hi
          have hInvNonneg : 0 ≤ (Real.sqrt lam)⁻¹ := by positivity
          let X : ℝ := (hi - lo + 1) * Real.sqrt lam
          let Y : ℝ := (Real.sqrt lam)⁻¹
          have hXnonneg : 0 ≤ X := by
            positivity
          have hYnonneg := hInvNonneg
          by_cases hlam1 : lam ≤ 1
          · have hInvOne : 1 ≤ 1 / Real.sqrt lam := by
              apply (le_div_iff₀ (Real.sqrt_pos.mpr hlam)).2
              simpa using by nlinarith [Real.sq_sqrt hlam.le]
            by_cases hNzero : N = 0
            · have hsingle :
                  ‖∑ n ∈ Finset.Icc a b, Erdos821.Classical.Deriv.e (f n)‖ = 1 := by
                rw [hsum]
                simp [hNzero, OAI.Problem337.ExponentialSum.phase_norm]
              have hYle : Y ≤ (6 * C + 16) * Y := by
                simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 6 * C + 16 by linarith) hInvNonneg
              have hYTarget : (6 * C + 16) * Y ≤
                  (6 * C + 16) * (X + Y) := by
                apply mul_le_mul_of_nonneg_left
                · linarith
                · positivity
              grind
            · have hNpos : 0 < N := Nat.pos_of_ne_zero hNzero
              rcases OAI.Problem337.second_derivative_signed_bounds
                  (deriv f) (iteratedDeriv 2 f) (Set.Ioo lo hi)
                  (convex_Ioo lo hi) lam (C * lam) hlam (by
                      intro y hy
                      exact Erdos821.Classical.Deriv.hasDerivAt_deriv_interior hf hy) (by grind) with
                hpos | hneg
              · have hinner := Erdos821.Classical.Deriv.discrete_second_derivative_bound_of_contDiff

                  N hf ha (by linarith) hlam hlam1 (by linarith) hpos
                have hfull :
                    ‖∑ i ∈ Finset.range (N + 1),
                        OAI.Problem337.ExponentialSum.phase (g i)‖ ≤
                      6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by
                  rw [Finset.sum_range_succ]
                  calc
                    _ ≤ _ := norm_add_le _ _
                    _ ≤ 6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 + 1 :=
                      add_le_add hinner (by simp [OAI.Problem337.ExponentialSum.phase_norm])
                    _ = 6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by ring
                have hterm : 6 * C * N * Real.sqrt lam ≤ 6 * C * X := by
                  have hmul := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ hi - lo + 1 by linarith) (Real.sqrt_nonneg lam)
                  dsimp [X]
                  nlinarith
                have hcompare : 6 * C * X + 16 * Y ≤
                    (6 * C + 16) * (X + Y) := by
                  calc
                    _ ≤ (6 * C + 16) * X + (6 * C + 16) * Y := by
                      exact add_le_add
                        (mul_le_mul_of_nonneg_right (by linarith) hXnonneg)
                        (mul_le_mul_of_nonneg_right (by linarith) hYnonneg)
                    _ = (6 * C + 16) * (X + Y) := by ring
                grind
              · let fneg : ℝ → ℝ := fun y => -f y
                have hiterNeg (y : ℝ) : iteratedDeriv 2 fneg y = -iteratedDeriv 2 f y := by
                  simp [fneg, iteratedDeriv_succ]
                have hright : a + N ≤ hi := by
                  linarith
                have hfull :
                    ‖∑ i ∈ Finset.range (N + 1),
                        OAI.Problem337.ExponentialSum.phase (g i)‖ ≤
                      6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by
                  rw [Finset.sum_range_succ]
                  calc
                    _ ≤ _ := norm_add_le _ _
                    _ ≤ 6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 + 1 :=
                      add_le_add (by
                          simpa only [fneg, OAI.Problem337.ExponentialSum.phase_neg,
                            ← map_sum, Complex.norm_conj] using Erdos821.Classical.Deriv.discrete_second_derivative_bound_of_contDiff

                                  N (show ContDiffOn ℝ 2 fneg (Set.Icc lo hi) by fun_prop) ha hright hlam hlam1 (by linarith) (show ∀ y ∈ Set.Ioo lo hi, lam ≤ iteratedDeriv 2 fneg y ∧ iteratedDeriv 2 fneg y ≤ C * lam by grind)) (by simp [OAI.Problem337.ExponentialSum.phase_norm])
                    _ = 6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by ring
                have hterm : 6 * C * N * Real.sqrt lam ≤ 6 * C * X := by
                  dsimp [X]
                  nlinarith [mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ hi - lo + 1 by linarith) (Real.sqrt_nonneg lam)]
                have hcompare : 6 * C * X + 16 * Y ≤
                    (6 * C + 16) * (X + Y) := by
                  calc
                    _ ≤ (6 * C + 16) * X + (6 * C + 16) * Y := by
                      exact add_le_add
                        (mul_le_mul_of_nonneg_right (by linarith) hXnonneg)
                        (mul_le_mul_of_nonneg_right (by linarith) hYnonneg)
                    _ = (6 * C + 16) * (X + Y) := by ring
                grind
          · have htrivial :
                ‖∑ n ∈ Finset.Icc a b, Erdos821.Classical.Deriv.e (f n)‖ ≤ (N : ℝ) + 1 := by
              rw [hsum]
              calc
                _ ≤ _ := norm_sum_le _ _
                _ = _ := by
                  simp [OAI.Problem337.ExponentialSum.phase_norm]
            have hXlower : hi - lo + 1 ≤ X := by
              dsimp [X]
              calc
                _ = (hi - lo + 1) * 1 := by ring
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt hlam.le]) (by linarith)
            have htarget : X ≤ (6 * C + 16) * (X + Y) := by
              nlinarith
            linarith
        · rw [show Finset.Icc a b = ∅ by grind, Finset.sum_empty, norm_zero]
          positivity⟩
