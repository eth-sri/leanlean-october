module

public import OAI.NumberTheory.DirichletL.Moments.Smooth

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentCauchy

open CenteredMomentSmooth FourierBridge

theorem bounded_row_cauchy {κ } (rows)
    (w A B : κ → ℂ) (hw : ∀ k ∈ rows, ‖w k‖ ≤ 1) :
    ‖∑ k ∈ rows, w k * A k * B k‖ ≤
      Real.sqrt (∑ k ∈ rows, ‖A k‖ ^ 2) * Real.sqrt (∑ k ∈ rows, ‖B k‖ ^ 2) := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k hk => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (hw k hk)) (norm_nonneg _)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt rows _ _

def leftColumn {α } (S) (c : α → ℂ)
    (V) (u : α → ℝ) (t)  :=
  ∑ i ∈ S, c i * columnPhase V (u i) t

def rightColumn {β } (T) (d : β → ℂ)
    (V) (v : β → ℝ) (t)  :=
  ∑ j ∈ T, star (d j) * columnPhase V (v j) t

lemma paired_columns_integrable {α β : Type*}
    (b : 𝓢(ℝ, ℂ)) (V) (ρ x)
    (S : Finset α) (T : Finset β) (c) (d)
    (u) (v) (z) :
    Integrable (fun t : ℝ => z * (rowPhase V ρ x t *
      leftColumn S c (V 2) u t * rightColumn T d (V 3) v t * b t)) := by
  convert integrable_finsetSum S (fun i _ => integrable_finsetSum T
        (fun j _ => separated_integrable b V ρ x (u i) (v j) (z * c i * star (d j)))) using 1
  funext t
  simp only [leftColumn, rightColumn, Finset.mul_sum, Finset.sum_mul, separatedKernel]
  rw [Finset.sum_comm]
  grind

theorem whole_kernel_row_estimate (W) (V)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {κ α β : Type*} (rows : Finset κ) (S : Finset α) (T : Finset β)
        (c : κ → α → ℂ) (d : κ → β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : κ → ℝ) (η : κ → ℂ),
      (∀ k ∈ rows, ‖η k‖ ≤ 1) →
      (∀ k ∈ rows, ‖V 0 (ρ k)‖ ≤ 1) → (∀ k ∈ rows, ‖V 1 (x k)‖ ≤ 1) →
      ∀ E : ℝ, 0 ≤ E →
      (∀ t : ℝ, Real.sqrt (∑ k ∈ rows, ‖leftColumn S (c k) (V 2) u t‖ ^ 2) *
        Real.sqrt (∑ k ∈ rows, ‖rightColumn T (d k) (V 3) v t‖ ^ 2) ≤ E * (1 + ‖t‖) ^ J) →
      (1 + R) ^ A * ‖∑ k ∈ rows, η k *
        (∑ i ∈ S, ∑ j ∈ T, c k i * star (d k j) *
          wholeKernel W V R (ρ k) (x k) (u i) (v j))‖ ≤ C * E := by
  obtain ⟨C, hC, hs⟩ := whole_product_pair_separation W V M hM hV A J
  refine ⟨C, hC, ?_⟩
  intro R hR κ α β rows S T c d u v ρ x η hη hV₀ hV₁ E hE he
  obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
  have hid (k : κ) := hb S T (c k) (d k) u v (ρ k) (x k)
  simp_rw [hid]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show ‖∑ k ∈ rows, η k * ∫ t : ℝ, rowPhase V (ρ k) (x k) t * leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t‖ ≤ E * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ by
          have hrow (k : κ) (hk : k ∈ rows) (t : ℝ) : ‖η k * rowPhase V (ρ k) (x k) t‖ ≤ 1 := by
            rw [norm_mul, rowPhase, norm_mul, norm_mul, norm_mul, logPhase_norm, logPhase_norm, mul_one, mul_one]
            exact (mul_le_of_le_one_left (by positivity) (hη k hk)).trans
              ((mul_le_of_le_one_left (norm_nonneg _) (hV₀ k hk)).trans (hV₁ k hk))
          have hpoint (t : ℝ) :
              ‖∑ k ∈ rows, η k * (rowPhase V (ρ k) (x k) t *
                leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t)‖ ≤
                E * ((1 + ‖t‖) ^ J * ‖b t‖) := by
            rw [show ∑ k ∈ rows, η k * (rowPhase V (ρ k) (x k) t * leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t) = (∑ k ∈ rows, η k * rowPhase V (ρ k) (x k) t * leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t) * b t by
                rw [Finset.sum_mul]
                grind, norm_mul]
            exact (mul_le_mul_of_nonneg_right ((bounded_row_cauchy rows (fun k => η k * rowPhase V (ρ k) (x k) t)
                  (fun k => leftColumn S (c k) (V 2) u t) (fun k => rightColumn T (d k) (V 3) v t)
                  (fun k hk => hrow k hk t)).trans (he t)) (norm_nonneg _)).trans_eq (by ring)
          calc
            _ = _ := by
              congr 1
              rw [integral_finsetSum _ (fun k _ =>
                paired_columns_integrable b V _ _ S T _ _ u v _)]
              apply Finset.sum_congr rfl
              intro k hk
              rw [integral_const_mul]
            _ ≤ _ :=
              norm_integral_le_of_norm_le ((JointLogSeparation.weighted_schwartz_integrable b J).const_mul E) (Filter.Eventually.of_forall hpoint)
            _ = _ := integral_const_mul _ _) (by positivity)
    _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hE
    _ = _ := mul_comm _ _
