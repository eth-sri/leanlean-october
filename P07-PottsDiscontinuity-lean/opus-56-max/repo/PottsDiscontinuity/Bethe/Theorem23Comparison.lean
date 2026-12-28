module

public import PottsDiscontinuity.Bethe.Theorem23MeanValue
public import PottsDiscontinuity.Bethe.Theorem23StabilityEstimate

/-! # Comparing the step density with the derivative of the counting function -/

@[expose] public section

open Set
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

theorem rootPartitionPoint_mem_large {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (i : Fin (k + 3)) :
    rootPartitionPoint (k + 1) p (by omega) i ∈ Icc (-(3 * Real.pi)) (3 * Real.pi) := by
  unfold rootPartitionPoint
  split
  · have hb := hp.1 ⟨k + 1 - 1, by omega⟩
    grind
  split
  · have hb := hp.1 ⟨0, by omega⟩
    grind
  have hb := hp.1 ⟨i.val - 1, by omega⟩
  grind

theorem exists_rootPartition_cell {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi) :
    ∃ j : Fin (k + 2), rootPartitionPoint (k + 1) p (by omega) j.castSucc ≤ t ∧
      t < rootPartitionPoint (k + 1) p (by omega) j.succ := by
  let q := rootPartitionPoint _ p (by omega)
  have hright : t < q (Fin.last _) := by
    have heq : q (Fin.last _) = p 0 + 2 * Real.pi := by
      convert rootPartitionPoint_end p (by omega) using 1 <;> congr 1
    linarith [ht.2, (hp.1 0).1]
  by_contra h
  have hstep (j : Fin _) (hj : q j.castSucc ≤ t) : q j.succ ≤ t := by
    grind
  have hall (i : Fin _) : q i ≤ t := Fin.induction (by
      have heq : q 0 = p (Fin.last k) - 2 * Real.pi := by
        rfl
      linarith [ht.1, (hp.1 (Fin.last k)).2]) hstep i
  grind

theorem exists_uniform_countingDerivative_lipschitz {Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) :
    ∃ L : ℝ, 0 < L ∧ ∀ Δ ≤ Δ₀, ∀ (N n : ℕ), 0 < N →
      ∀ (p : Fin n → ℝ), p ∈ S_n n → 2 * n ≤ N →
      ∀ x ∈ Icc (-(3 * Real.pi)) (3 * Real.pi),
      ∀ y ∈ Icc (-(3 * Real.pi)) (3 * Real.pi),
        |betheCountingDerivative Δ N n p x - betheCountingDerivative Δ N n p y| ≤ L * |x - y| := by
  obtain ⟨C, hC, hkernel⟩ := exists_uniform_d1Theta_box_bounds hΔ₀ (3 * Real.pi)
  refine ⟨C / (2 * Real.pi), by positivity, fun Δ hΔ N n hN p hp hs x hx y hy => ?_⟩
  have hNc : (0 : ℝ) < N := by exact_mod_cast hN
  have hsize : n ≤ N := by omega
  have hterm (j : Fin n) : |d1Theta Δ x (p j) - d1Theta Δ y (p j)| ≤ C * |x - y| := by
    have hpj : p j ∈ Icc (-(3 * Real.pi)) (3 * Real.pi) := by
      constructor <;> linarith [(hp.1 j).1, (hp.1 j).2]
    simpa using (by grind)
  have hsum : |∑ j : Fin n, (d1Theta Δ x (p j) - d1Theta Δ y (p j))| ≤
      N * (C * |x - y|) := by
    calc
      _ ≤ ∑ j : Fin n, |d1Theta Δ x _ - d1Theta Δ y _| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, C * |x - y| := Finset.sum_le_sum (by grind)
      _ = n * (C * |x - y|) := by simp
      _ ≤ N * (C * |x - y|) := by gcongr
  have hid : betheCountingDerivative Δ N n p x - betheCountingDerivative Δ N n p y =
      (∑ j : Fin n, (d1Theta Δ x (p j) - d1Theta Δ y (p j))) / (N * (2 * Real.pi)) := by
    rw [Finset.sum_sub_distrib]
    unfold betheCountingDerivative
    ring
  rw [hid, abs_div, abs_of_pos (mul_pos hNc (by positivity))]
  apply (div_le_iff₀ (by positivity)).2
  apply hsum.trans_eq
  field_simp

/-- Step-density error is bounded by the counting derivative error plus a mesh
term. Comparing `f_p'(ξ)` directly with `f_p'(t)` avoids evaluating the density
or the weighted norm outside the physical interval. -/
theorem exists_uniform_step_counting_comparison {Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Δ : ℝ) (hΔ : Δ ≤ Δ₀),
      ∀ (N k : ℕ) (p : Fin (k + 1) → ℝ) (hp : p ∈ S_n (k + 1))
        (hs : 2 * (k + 1) ≤ N), DiscreteBetheEquation Δ N (k + 1) p →
      ∀ (D : ℝ), 0 ≤ D →
      ∀ (hbdd : BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
        |Xi (lamOf Δ) α *
          (rootStepDensity N (k + 1) p hp (by omega) hs (kMap (lamOf Δ) α) -
            rho Δ (kMap (lamOf Δ) α))|)),
      (∀ j : Fin (k + 2),
        rootPartitionPoint (k + 1) p (by omega) j.succ -
          rootPartitionPoint (k + 1) p (by omega) j.castSucc ≤ D / N) →
      densityNorm Δ (lt_of_le_of_lt hΔ hΔ₀)
        (fun x => rootStepDensity N (k + 1) p hp (by omega) hs x - rho Δ x) hbdd ≤
      densityNorm Δ (lt_of_le_of_lt hΔ hΔ₀)
        (fun x => betheCountingDerivative Δ N (k + 1) p x - rho Δ x)
        (countingError_bddAbove (lt_of_le_of_lt hΔ hΔ₀) N (k + 1) p) + A * D / N := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_countingDerivative_lipschitz hΔ₀
  obtain ⟨X, hX, hupper⟩ := exists_uniform_Xi_upper_bound hΔ₀
  refine ⟨X * L, mul_pos hX hL, fun Δ hΔ N k p hp hs hBE D hD hbdd hmesh => ?_⟩
  have hNnat : 0 < N := by omega
  have hΔvalid := hΔ.trans_lt hΔ₀
  let s := rootStepDensity N _ p hp (by omega) hs
  let Sf := densityNorm Δ hΔvalid
    (fun x => betheCountingDerivative Δ N _ p x - rho Δ x)
    (countingError_bddAbove hΔvalid N _ p)
  have hpoint (α : ℝ) (hα : α ∈ Icc (-Real.pi) Real.pi) :
      |Xi (lamOf Δ) α * (s (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))| ≤
        Sf + (X * L) * D / N := by
    let t := kMap (lamOf Δ) α
    have ht  := kMap_mem_Icc (lamOf_pos hΔvalid) hα
    obtain ⟨j, hcell⟩ := exists_rootPartition_cell hp ht
    obtain ⟨ξ, hξ, hmean⟩ := exists_betheCountingDerivative_cell_mean hΔvalid hNnat p hp hs hBE j
    have hdist : |ξ - t| ≤ rootPartitionPoint _ p (by omega) j.succ -
        rootPartitionPoint _ p (by omega) j.castSucc := by
      grind
    have hstep : s t = betheCountingDerivative Δ N _ p ξ :=
      by grind [rootStepDensity_on_cell]
    have herr : |s t - betheCountingDerivative Δ N _ p t| ≤ L * (D / N) := by
      rw [hstep]
      apply (hLip Δ hΔ N (k + 1) hNnat p hp hs ξ (by grind [rootPartitionPoint_mem_large]) t (by
          grind)).trans
      grind [mul_le_mul_of_nonneg_left]
    have hweighted : |Xi (lamOf Δ) α * (s t - betheCountingDerivative Δ N (k + 1) p t)| ≤
        X * (L * (D / (N : ℝ))) := by
      grind [Xi_pos, lamOf_pos, mul_le_mul]
    have hfpoint : |Xi (lamOf Δ) α * (betheCountingDerivative Δ N (k + 1) p t - rho Δ t)| ≤ Sf :=
      by grind [densityNorm_pointwise_le]
    have hid : Xi (lamOf Δ) α * (s t - rho Δ t) =
        Xi (lamOf Δ) α * (s t - betheCountingDerivative Δ N (k + 1) p t) +
          Xi (lamOf Δ) α * (betheCountingDerivative Δ N (k + 1) p t - rho Δ t) := by ring
    grind 
  apply csSup_le
  · exact ⟨_, ⟨⟨0, by grind [Real.pi_pos]⟩, rfl⟩⟩
  · rintro _ ⟨α, rfl⟩
    exact hpoint α α.property

end PottsDiscontinuity.Bethe
