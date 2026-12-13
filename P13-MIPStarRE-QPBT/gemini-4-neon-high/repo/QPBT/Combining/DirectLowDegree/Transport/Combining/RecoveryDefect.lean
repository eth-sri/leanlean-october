module

public import QPBT.Combining.DirectLowDegree.Transport.Combining.Recovery
public import QPBT.Games.Sandwich

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum
open DistanceCalculus
open SandwichProduct

noncomputable section

private lemma pair_sum_eq {β Γ R : Type*} [Fintype β] [DecidableEq β]
    [Fintype Γ] [DecidableEq Γ] [Fintype R] [DecidableEq R]
    (w : β → Γ → ℝ) (e : β → R) (f : Γ → R) :
    (∑ r : R, ∑ b ∈ Finset.univ.filter (fun b => e b = r),
      ∑ g ∈ Finset.univ.filter (fun g => f g = r), w b g) =
      ∑ b : β, ∑ g : Γ, if e b = f g then w b g else 0 := by
  classical
  have h1 (r : R) : (∑ b ∈ Finset.univ.filter (fun b => e b = r),
      ∑ g ∈ Finset.univ.filter (fun g => f g = r), w b g) =
      ∑ b, ∑ g, if e b = r ∧ f g = r then w b g else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : e b = r
    · simp only [hb, ite_true, Finset.sum_filter, true_and]
    · simp [hb]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hbg : e b = f g
  · rw [hbg]; simp
  · rw [if_neg hbg]; exact Finset.sum_eq_zero fun r _ => by
      simp only [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact (hbg (h1.trans h2.symm)).elim

private lemma recovery_avg_le {X Y β Γ R : Type*}
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype β] [DecidableEq β] [Fintype Γ] [DecidableEq Γ] [Fintype R] [DecidableEq R]
    (w : X → β → Γ → ℝ) (W : Γ → ℝ) (f : X → Γ → β)
    (e₁ : X → Y → β → R) (f₁ : X → Y → Γ → R) (F : X → Γ → ℝ) (η : ℝ)
    (hw : ∀ x b g, 0 ≤ w x b g) (hW : ∀ g, 0 ≤ W g)
    (hfiber : ∀ x g, (∑ b, w x b g) = W g) (hWsum : (∑ g, W g) = 1)
    (hFb : ∀ x b g, avgOver (uniformDistribution Y)
      (fun y => if f x g ≠ b ∧ e₁ x y b = f₁ x y g then (1 : ℝ) else 0) ≤ F x g)
    (hFa : ∀ g, avgOver (uniformDistribution X) (fun x => F x g) ≤ η) :
    avgOver (uniformDistribution X) (fun x => avgOver (uniformDistribution Y)
        (fun y => ∑ b, ∑ g, if e₁ x y b = f₁ x y g then w x b g else 0)) ≤
      avgOver (uniformDistribution X) (fun x => ∑ b, ∑ g, if f x g = b then w x b g else 0) + η := by
  classical
  have hstep (x : X) : avgOver (uniformDistribution Y)
      (fun y => ∑ b, ∑ g, if e₁ x y b = f₁ x y g then w x b g else 0) ≤
      (∑ b, ∑ g, if f x g = b then w x b g else 0) + ∑ g, W g * F x g := by
    rw [avgOver_sum, Finset.sum_congr rfl fun b _ => avgOver_sum _ _]
    have hterm (b : β) (g : Γ) : avgOver (uniformDistribution Y)
        (fun y => if e₁ x y b = f₁ x y g then w x b g else 0) ≤
        (if f x g = b then w x b g else 0) + w x b g * F x g := by
      calc _ ≤ avgOver (uniformDistribution Y) (fun y => (if f x g = b then w x b g else 0) +
              (if f x g ≠ b ∧ e₁ x y b = f₁ x y g then (1 : ℝ) else 0) * w x b g) :=
            avgOver_mono _ _ _ fun y => by
              by_cases hy : e₁ x y b = f₁ x y g <;> by_cases hb : f x g = b <;> simp [hy, hb, hw x b g]
        _ ≤ _ := by
            rw [avgOver_add, avgOver_uniform_const, avgOver_mul_const]
            nlinarith [mul_le_mul_of_nonneg_right (hFb x b g) (hw x b g)]
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun g _ => hterm b g).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ => by rw [← Finset.sum_mul, hfiber]
  refine (avgOver_mono _ _ _ hstep).trans ?_
  rw [avgOver_add]
  have hswap : avgOver (uniformDistribution X) (fun x => ∑ g, W g * F x g) =
      ∑ g, W g * avgOver (uniformDistribution X) (fun x => F x g) := by
    rw [avgOver_sum]; exact Finset.sum_congr rfl fun g _ => avgOver_const_mul _ _ _
  rw [hswap]
  have hfin : (∑ g, W g * avgOver (uniformDistribution X) (fun x => F x g)) ≤ η :=
    (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hFa g) (hW g)).trans_eq
      (by rw [← Finset.sum_mul, hWsum, one_mul])
  linarith

variable {X Y β Γ R ιA ιB : Type*}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype β] [DecidableEq β] [Fintype Γ] [DecidableEq Γ] [Fintype R] [DecidableEq R]
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

theorem consistencyDefect_le_of_recoveryBound
    (A : X → Measurement β ιA) (B : Measurement Γ ιB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (f : X → Γ → β) (e₁ : X → Y → β → R) (f₁ : X → Y → Γ → R)
    (F : X → Γ → ℝ) (η : ℝ)
    (hFbound : ∀ x b g, avgOver (uniformDistribution Y)
      (fun y => if f x g ≠ b ∧ e₁ x y b = f₁ x y g then (1 : ℝ) else 0) ≤ F x g)
    (hFavg : ∀ g, avgOver (uniformDistribution X) (fun x => F x g) ≤ η) :
    consistencyDefect (uniformDistribution X)
        (fun x b => heteroKron ((A x).effect b) 1)
        (fun x b => heteroKron 1 ((B.postprocess (f x)).effect b)) ψ ≤
      consistencyDefect (uniformDistribution (X × Y))
        (fun z r => heteroKron (((A z.1).postprocess (e₁ z.1 z.2)).effect r) 1)
        (fun z r => heteroKron 1 ((B.postprocess (f₁ z.1 z.2)).effect r)) ψ + η := by
  classical
  let w (x : X) (b : β) (g : Γ) := stateQForm ψ (heteroKron ((A x).effect b) (B.effect g))
  let W (g : Γ) := stateQForm ψ (heteroKron (1 : Op ιA) (B.effect g))
  have h1 : consistencyDefect (uniformDistribution X)
      (fun x b => heteroKron ((A x).effect b) 1)
      (fun x b => heteroKron 1 ((B.postprocess (f x)).effect b)) ψ =
      1 - avgOver (uniformDistribution X) (fun x => ∑ b, ∑ g, if f x g = b then w x b g else 0) := by
    have h := consistencyDefect_eq_one_sub_overlap (uniformDistribution X)
      (fun x => leftPlacedMeasurement (ιB := ιB) (A x))
      (fun x => rightPlacedMeasurement (ιA := ιA) (B.postprocess (f x))) ψ (uniformDistribution_isProbability _) hψ
    simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at h
    rw [h]; congr 1; refine avgOver_congr _ _ _ fun x => Finset.sum_congr rfl fun b _ => ?_
    rw [placed_product_stateQForm_eq, Measurement.postprocess_effect, heteroKron_finset_sum_right,
      stateQForm_finset_sum, Finset.sum_filter]
  have h2 : consistencyDefect (uniformDistribution (X × Y))
      (fun z r => heteroKron (((A z.1).postprocess (e₁ z.1 z.2)).effect r) 1)
      (fun z r => heteroKron 1 ((B.postprocess (f₁ z.1 z.2)).effect r)) ψ =
      1 - avgOver (uniformDistribution X) (fun x => avgOver (uniformDistribution Y)
        (fun y => ∑ b, ∑ g, if e₁ x y b = f₁ x y g then w x b g else 0)) := by
    have h := consistencyDefect_eq_one_sub_overlap (uniformDistribution (X × Y))
      (fun (z : X × Y) => leftPlacedMeasurement (ιB := ιB) ((A z.1).postprocess (e₁ z.1 z.2)))
      (fun (z : X × Y) => rightPlacedMeasurement (ιA := ιA) (B.postprocess (f₁ z.1 z.2))) ψ
      (uniformDistribution_isProbability _) hψ
    simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at h
    rw [h, ← avgOver_uniform_prod (fun x y => ∑ b, ∑ g, if e₁ x y b = f₁ x y g then w x b g else 0)]
    congr 1; refine avgOver_congr _ _ _ fun z => ?_
    simp_rw [placed_product_stateQForm_eq, Measurement.postprocess_effect, heteroKron_finset_sum_left,
      heteroKron_finset_sum_right, stateQForm_finset_sum]
    exact pair_sum_eq (w z.1) (e₁ z.1 z.2) (f₁ z.1 z.2)
  rw [h1, h2]
  have hkey := recovery_avg_le w W f e₁ f₁ F η
    (fun x b g => stateQForm_nonneg ψ (kronecker_nonneg ((A x).pos b) (B.pos g)))
    (fun g => stateQForm_nonneg ψ (kronecker_nonneg Matrix.PosSemidef.one.nonneg (B.pos g)))
    (fun x g => by dsimp [w, W]; rw [← (A x).sum_eq_one, heteroKron_finset_sum_left, stateQForm_finset_sum])
    (by dsimp [W]; rw [← stateQForm_finset_sum, ← heteroKron_finset_sum_right, B.sum_eq_one,
      heteroKron_one_one, stateQForm_one, hψ, one_pow])
    hFbound hFavg
  linarith

theorem consistencyDefect_le_of_recoveryBound_right
    (A : X → Measurement β ιB) (B : Measurement Γ ιA)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (f : X → Γ → β) (e₁ : X → Y → β → R) (f₁ : X → Y → Γ → R)
    (F : X → Γ → ℝ) (η : ℝ)
    (hFbound : ∀ x b g, avgOver (uniformDistribution Y)
      (fun y => if f x g ≠ b ∧ e₁ x y b = f₁ x y g then (1 : ℝ) else 0) ≤ F x g)
    (hFavg : ∀ g, avgOver (uniformDistribution X) (fun x => F x g) ≤ η) :
    consistencyDefect (uniformDistribution X)
        (fun x b => heteroKron ((B.postprocess (f x)).effect b) 1)
        (fun x b => heteroKron 1 ((A x).effect b)) ψ ≤
      consistencyDefect (uniformDistribution (X × Y))
        (fun z r => heteroKron ((B.postprocess (f₁ z.1 z.2)).effect r) 1)
        (fun z r => heteroKron 1
          (((A z.1).postprocess (e₁ z.1 z.2)).effect r)) ψ + η := by
  classical
  let w (x : X) (b : β) (g : Γ) := stateQForm ψ (heteroKron (B.effect g) ((A x).effect b))
  let W (g : Γ) := stateQForm ψ (heteroKron (B.effect g) (1 : Op ιB))
  have h1 : consistencyDefect (uniformDistribution X)
      (fun x b => heteroKron ((B.postprocess (f x)).effect b) 1)
      (fun x b => heteroKron 1 ((A x).effect b)) ψ =
      1 - avgOver (uniformDistribution X) (fun x => ∑ b, ∑ g, if f x g = b then w x b g else 0) := by
    have h := consistencyDefect_eq_one_sub_overlap (uniformDistribution X)
      (fun x => leftPlacedMeasurement (ιB := ιB) (B.postprocess (f x)))
      (fun x => rightPlacedMeasurement (ιA := ιA) (A x)) ψ (uniformDistribution_isProbability _) hψ
    simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at h
    rw [h]; congr 1; refine avgOver_congr _ _ _ fun x => Finset.sum_congr rfl fun b _ => ?_
    rw [placed_product_stateQForm_eq, Measurement.postprocess_effect, heteroKron_finset_sum_left,
      stateQForm_finset_sum, Finset.sum_filter]
  have h2 : consistencyDefect (uniformDistribution (X × Y))
      (fun z r => heteroKron ((B.postprocess (f₁ z.1 z.2)).effect r) 1)
      (fun z r => heteroKron 1 (((A z.1).postprocess (e₁ z.1 z.2)).effect r)) ψ =
      1 - avgOver (uniformDistribution X) (fun x => avgOver (uniformDistribution Y)
        (fun y => ∑ b, ∑ g, if e₁ x y b = f₁ x y g then w x b g else 0)) := by
    have h := consistencyDefect_eq_one_sub_overlap (uniformDistribution (X × Y))
      (fun (z : X × Y) => leftPlacedMeasurement (ιB := ιB) (B.postprocess (f₁ z.1 z.2)))
      (fun (z : X × Y) => rightPlacedMeasurement (ιA := ιA) ((A z.1).postprocess (e₁ z.1 z.2))) ψ
      (uniformDistribution_isProbability _) hψ
    simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at h
    rw [h, ← avgOver_uniform_prod (fun x y => ∑ b, ∑ g, if e₁ x y b = f₁ x y g then w x b g else 0)]
    congr 1; refine avgOver_congr _ _ _ fun z => ?_
    simp_rw [placed_product_stateQForm_eq, Measurement.postprocess_effect, heteroKron_finset_sum_left,
      heteroKron_finset_sum_right, stateQForm_finset_sum]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
    exact pair_sum_eq (w z.1) (e₁ z.1 z.2) (f₁ z.1 z.2)
  rw [h1, h2]
  have hkey := recovery_avg_le w W f e₁ f₁ F η
    (fun x b g => stateQForm_nonneg ψ (kronecker_nonneg (B.pos g) ((A x).pos b)))
    (fun g => stateQForm_nonneg ψ (kronecker_nonneg (B.pos g) Matrix.PosSemidef.one.nonneg))
    (fun x g => by dsimp [w, W]; rw [← (A x).sum_eq_one, heteroKron_finset_sum_right, stateQForm_finset_sum])
    (by dsimp [W]; rw [← stateQForm_finset_sum, ← heteroKron_finset_sum_left, B.sum_eq_one,
      heteroKron_one_one, stateQForm_one, hψ, one_pow])
    hFbound hFavg
  linarith

end

end MIPStarRE.QPBT
