module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Tactic

/-!
# Linear Volterra equations in a Banach algebra

For a bounded, strongly measurable coefficient `C : ℝ → A` with values in a complete
normed algebra `A`, the linear integral equation `W(θ) = 1 + ∫₀^θ C(s) W(s) ds` has a
continuous solution on `[0, L]`, given by the Picard (Dyson) series.  This is the
existence part of Lemmas 4.4 and 10.2 of the paper.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace PolyaNeumann

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A]

/-- The Picard iterates (terms of the Dyson series). -/
def picardTerm (C : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n + 1 => fun θ => ∫ s in (0 : ℝ)..θ, C s * picardTerm C n s

variable {C : ℝ → A} {M : ℝ}

lemma intervalIntegrable_of_bounded {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hf : AEStronglyMeasurable f volume) {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const hf.restrict
    (Filter.Eventually.of_forall hB)

omit [CompleteSpace A] in
lemma picardTerm_continuous (hC : AEStronglyMeasurable C volume) (hM : ∀ s, ‖C s‖ ≤ M) :
    ∀ n, Continuous (picardTerm C n)
  | 0 => continuous_const
  | n + 1 => intervalIntegral.continuous_primitive
      (fun a b => (intervalIntegrable_of_bounded hC hM a b).mul_continuousOn
        (picardTerm_continuous hC hM n).continuousOn) 0

omit [CompleteSpace A] in
lemma picardTerm_bound (hC : AEStronglyMeasurable C volume) (hM : ∀ s, ‖C s‖ ≤ M) :
    ∀ n θ, 0 ≤ θ → ‖picardTerm C n θ‖ ≤ ‖(1 : A)‖ * (M * θ) ^ n / n.factorial
  | 0, θ, _ => by simp [picardTerm]
  | n + 1, θ, hθ => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    simp only [picardTerm]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => M *
      (‖(1 : A)‖ * (M * s) ^ n / n.factorial)) hθ ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
    · exact Filter.Eventually.of_forall fun s hs => (norm_mul_le _ _).trans (mul_le_mul
        (hM s) (picardTerm_bound hC hM n s hs.1.le) (norm_nonneg _) hM0)
    · have : (fun s : ℝ => M * (‖(1 : A)‖ * (M * s) ^ n / n.factorial)) =
          fun s => (M * ‖(1 : A)‖ * M ^ n / n.factorial) * s ^ n := by
        funext s; rw [mul_pow]; ring
      rw [this, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- Existence for the linear Volterra equation `W(θ) = 1 + ∫₀^θ C(s) W(s) ds` on `[0, L]`
with a bounded strongly measurable coefficient. -/
theorem exists_volterra_solution (hC : AEStronglyMeasurable C volume) (hM : ∀ s, ‖C s‖ ≤ M)
    (L : ℝ) :
    ∃ W : ℝ → A, ContinuousOn W (Set.Icc 0 L) ∧
      ∀ θ ∈ Set.Icc 0 L, W θ = 1 + ∫ s in (0 : ℝ)..θ, C s * W s := by
  set W : ℝ → A := fun θ => ∑' n, picardTerm C n θ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let b n := ‖(1 : A)‖ * (M * L)^n / (n : ℕ).factorial
  have hb : Summable b := by
    simpa [b,mul_div_assoc] using (Real.summable_pow_div_factorial (M*L)).mul_left ‖(1 : A)‖
  have hh n θ (hθ : θ ∈ Set.Icc 0 L) : ‖picardTerm C n θ‖ ≤ b n := by
    refine (picardTerm_bound hC hM n θ hθ.1).trans ?_
    unfold b; gcongr
    · exact mul_nonneg hM0 hθ.1
    · exact hθ.2
  have hsum θ (hθ : θ ∈ Set.Icc 0 L) : HasSum (fun n => picardTerm C n θ) (W θ) :=
    (hb.of_norm_bounded fun n => hh n θ hθ).hasSum
  refine ⟨W,continuousOn_tsum (fun n => (picardTerm_continuous hC hM n).continuousOn) hb hh, ?_⟩
  intro θ hθ
  have hsub : Set.uIoc 0 θ ⊆ Set.Icc 0 L := Set.uIoc_subset_uIcc.trans
    (Set.uIcc_subset_Icc ⟨le_rfl,hθ.1.trans hθ.2⟩ hθ)
  have key : HasSum (fun n => ∫ s in (0 : ℝ)..θ, C s * picardTerm C n s)
      (∫ s in (0 : ℝ)..θ, C s * W s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => M * b n) (fun n => ?_) (fun n => ?_)
      ?_ ?_ ?_
    · exact (hC.mul (picardTerm_continuous hC hM n).aestronglyMeasurable).restrict
    · refine Filter.Eventually.of_forall fun s hs => ?_
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hM s) (hh n s (hsub hs)) (norm_nonneg _) hM0)
    · exact Filter.Eventually.of_forall fun s _ => hb.mul_left M
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun s hs => (hsum s (hsub hs)).mul_left (C s)
  have h2 : HasSum (fun n => picardTerm C (n + 1) θ) (W θ - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr (hsum θ hθ)
    simpa [picardTerm] using this
  have h3 := key.unique h2
  rw [h3]; abel

end PolyaNeumann
