/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosLaplaceBounds
public import DOZZ.GMC.StandardGaussianBoundedStein

@[expose] public section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The linear image of a finite field vector. -/
def finiteChaosLinearImageVector {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => ∑ l, A i l * x l

/-- Conditional form of the Laplace-score IBP with a deterministic field shift. It is the
single-block identity used after fixing the other independent interpolation block. -/
theorem finiteChaos_laplace_score_shifted_standardGaussian_ibp
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c a v : Fin (n + 1) → ℝ) (γ s : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hs : 0 ≤ s) (i : Fin (n + 1)) :
    ∫ x, (∑ k, A i k * x k) *
        (finiteChaosVectorWeight a v γ
          (fun j => ∑ k, A j k * x k + c j) i *
          (-s * Real.exp (-s * finiteChaosVectorMass a v γ
            (fun j => ∑ k, A j k * x k + c j))))
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) =
      ∑ j, (∑ k, A i k * A j k) *
        ∫ x,
          (γ * (if i = j then
              finiteChaosVectorWeight a v γ
                (fun l => ∑ k, A l k * x k + c l) i *
                (-s * Real.exp (-s * finiteChaosVectorMass a v γ
                  (fun l => ∑ k, A l k * x k + c l))) else 0) +
            γ * finiteChaosVectorWeight a v γ
              (fun l => ∑ k, A l k * x k + c l) i *
              finiteChaosVectorWeight a v γ
                (fun l => ∑ k, A l k * x k + c l) j *
                (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ
                  (fun l => ∑ k, A l k * x k + c l))))
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  classical
  let a' : Fin (n + 1) → ℝ := fun j => a j * Real.exp (γ * c j)
  have ha' : ∀ j, 0 ≤ a' j := fun j => mul_nonneg (ha j) (Real.exp_nonneg _)
  have hweight (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
      finiteChaosVectorWeight a' v γ (fun l => ∑ k, A l k * x k) j =
        finiteChaosVectorWeight a v γ (fun l => ∑ k, A l k * x k + c l) j := by
    simp only [finiteChaosVectorWeight, a', mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmass (x : Fin (n + 1) → ℝ) :
      finiteChaosVectorMass a' v γ (fun l => ∑ k, A l k * x k) =
        finiteChaosVectorMass a v γ (fun l => ∑ k, A l k * x k + c l) :=
    Finset.sum_congr rfl fun j _ => hweight x j
  simp_rw [← hweight, ← hmass]
  let T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := finiteChaosLinearImageVector A
  let F' : ℝ → ℝ := fun z => -s * Real.exp (-s * z)
  let F'' : ℝ → ℝ := fun z => s ^ 2 * Real.exp (-s * z)
  let G : (Fin (n + 1) → ℝ) → ℝ := fun x => finiteChaosVectorWeight a' v γ x i * F' (finiteChaosVectorMass a' v γ x)
  let D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j =>
    γ * (if i = j then finiteChaosVectorWeight a' v γ x i * F' (finiteChaosVectorMass a' v γ x) else 0) +
      γ * finiteChaosVectorWeight a' v γ x i * finiteChaosVectorWeight a' v γ x j * F'' (finiteChaosVectorMass a' v γ x)
  have hchain (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
      HasDerivAt (fun u => G (T (Function.update x k u))) (∑ j, A j k * D (T x) j) (x k) := by
    have hT (j : Fin (n + 1)) : HasDerivAt (fun u => T (Function.update x k u) j) (A j k) (x k) := by
      have hform (u : ℝ) : T (Function.update x k u) j = T x j + A j k * (u - x k) := by
        calc T (Function.update x k u) j
            = ∑ l, (A j l * x l + A j l * (if l = k then u - x k else 0)) :=
              Finset.sum_congr rfl fun l _ => by
                by_cases hl : l = k
                · subst hl; simp; ring
                · simp [hl]
          _ = T x j + A j k * (u - x k) := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single k (fun l _ h => by simp [h]) (fun hk => (hk (Finset.mem_univ k)).elim)]
              simp
      have hsub : HasDerivAt (fun u : ℝ => u - x k) 1 (x k) := by simpa using (hasDerivAt_id (x k)).sub_const (x k)
      have hmul : HasDerivAt (fun u : ℝ => A j k * (u - x k)) (A j k) (x k) := by simpa using hsub.const_mul (A j k)
      have hlin := (hasDerivAt_const (x k) (T x j)).add hmul
      simpa using hlin.congr_of_eventuallyEq (Eventually.of_forall hform)
    have hWeight (j : Fin (n + 1)) : HasDerivAt (fun u => finiteChaosVectorWeight a' v γ (T (Function.update x k u)) j)
        (γ * A j k * finiteChaosVectorWeight a' v γ (T x) j) (x k) := by
      have hExp := ((hT j).const_mul γ).sub_const (γ ^ 2 / 2 * v j)
      exact (((Real.hasDerivAt_exp _).comp (x k) hExp).const_mul (a' j)).congr_deriv (by simp [finiteChaosVectorWeight, Function.update_eq_self]; ring)
    have hMass : HasDerivAt (fun u => finiteChaosVectorMass a' v γ (T (Function.update x k u)))
        (γ * ∑ j, A j k * finiteChaosVectorWeight a' v γ (T x) j) (x k) := by
      simpa [finiteChaosVectorMass, Finset.mul_sum, mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hWeight j
    have hF' (z : ℝ) : HasDerivAt F' (F'' z) z := by
      have hlin : HasDerivAt (fun u : ℝ => -s * u) (-s) z := by simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (-s)
      exact (((Real.hasDerivAt_exp (-s * z)).comp z hlin).const_mul (-s)).congr_deriv (by dsimp [F'']; ring)
    have hFmass := (hF' _).comp (x k) hMass
    simp only [Function.comp_def, Function.update_eq_self] at hFmass
    exact ((hWeight i).mul hFmass).congr_deriv (by
      simp_rw [D, mul_add, Finset.sum_add_distrib]
      have hdiag : ∑ j, A j k * (γ * if i = j then finiteChaosVectorWeight a' v γ (T x) i * F' (finiteChaosVectorMass a' v γ (T x)) else 0) =
          A i k * (γ * (finiteChaosVectorWeight a' v γ (T x) i * F' (finiteChaosVectorMass a' v γ (T x)))) := by
        rw [Finset.sum_eq_single i (fun j _ h => by simp [h.symm]) (by simp)]; simp only [ite_true]
      rw [hdiag, show (∑ j, A j k * (γ * finiteChaosVectorWeight a' v γ (T x) i * finiteChaosVectorWeight a' v γ (T x) j * F'' (finiteChaosVectorMass a' v γ (T x)))) =
        (γ * finiteChaosVectorWeight a' v γ (T x) i * F'' (finiteChaosVectorMass a' v γ (T x))) * ∑ j, A j k * finiteChaosVectorWeight a' v γ (T x) j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      simp [Function.update_eq_self]; ring)
  have hderiv : ∀ k (y : Fin n → ℝ) r,
      HasDerivAt
        (fun u => G (fun j => ∑ l, A j l * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (u, y) l))
        (∑ j, A j k * D (fun j => ∑ l, A j l * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (r, y) l) j) r := by
    intro k y r
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    let x : Fin (n + 1) → ℝ := e.symm (r, y)
    have hxk : x k = r := by simp [x, e]
    have hpath (u : ℝ) : e.symm (u, y) = Function.update x k u :=
      (Fin.update_insertNth (α := fun _ : Fin (n + 1) => ℝ) k r u y).symm
    have hcongr := (hchain x k).congr_of_eventuallyEq (f₁ := fun u => G (T (e.symm (u, y)))) (Eventually.of_forall fun u => by dsimp only; rw [hpath u])
    have toSemiring : ∀ {f : ℝ → ℝ} {f' u : ℝ}, HasDerivAt f f' u →
        @HasDerivAt ℝ DenselyNormedField.toNontriviallyNormedField ℝ Real.instAddCommGroup Semiring.toModule
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' u := fun h => by
      have h1 : (Real.normedAddCommGroup.toAddCommGroup : AddCommGroup ℝ) = Real.instAddCommGroup := rfl
      have h2 : (RCLike.toInnerProductSpaceReal.toModule : Module ℝ ℝ) = Semiring.toModule := by ext; rfl
      cases h1; cases h2; exact h
    have hLin (z : Fin (n + 1) → ℝ) : finiteChaosLinearImageVector A z = fun j => ∑ l, A j l * z l := rfl
    simpa [e, x, hxk, T, hLin, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using toSemiring hcongr
  have hGmeas : Measurable G := by dsimp [G, F']; fun_prop [finiteChaosVectorWeight, finiteChaosVectorMass]
  have hDmeas : Measurable D := measurable_pi_iff.mpr fun j => by
    by_cases hij : i = j <;> simp [D, F', F'', hij] <;> fun_prop [finiteChaosVectorWeight, finiteChaosVectorMass]
  simpa [T, G, D, F', F'', finiteChaosLinearImageVector] using
    gaussianLinearImage_pi_integration_by_parts_of_bounded A G D hderiv hGmeas hDmeas 1 (5 * |γ|)
      (fun x => finiteChaos_laplace_first_weight_bound a' v γ s ha' hs (T x) i)
      (fun x j => finiteChaos_laplace_score_derivative_norm_le a' v γ s ha' hs (T x) i j) i

end DOZZ.Proofs
