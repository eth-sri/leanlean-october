module

public import Erdos821.S34.KernelTransport
public import Erdos821.S34.MajorPrecision

@[expose] public noncomputable section

namespace Erdos821.S34Core
open scoped Classical

theorem weighted_l1_le_l2 {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hprob : ∑ x, w x = 1) (f : α → ℂ) :
    (∑ x, w x * ‖f x‖) ≤ Real.sqrt (∑ x, w x * ‖f x‖ ^ 2) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) <| sq_nonneg _)
    fun x _ => le_of_eq <| by ring
  rw [hprob, one_mul] at hc
  have hn : 0 ≤ ∑ x, w x * ‖f x‖ := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) <| norm_nonneg _
  have he : 0 ≤ ∑ x, w x * ‖f x‖ ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) <| sq_nonneg _
  have hs := Real.sq_sqrt he
  nlinarith [Real.sqrt_nonneg (∑ x, w x * ‖f x‖ ^ 2)]

theorem independent_pairing_bound {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hR : ∀ x y, ‖R x y‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤
      E * Real.sqrt (∑ x, w x * ‖g x‖ ^ 2) * Real.sqrt (∑ y, v y * ‖f y‖ ^ 2) := by
  have hlw := weighted_l1_le_l2 w hw hwprob g
  calc
    _ ≤ ∑ x, ∑ y, ‖(w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ := norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun x _ => norm_sum_le _ _
    _ ≤ ∑ x, ∑ y, E * (w x * ‖g x‖) * (v y * ‖f y‖) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| hw x, abs_of_nonneg <| hv y]
      convert (mul_le_mul_of_nonneg_left (hR x y)
        <| mul_nonneg (mul_nonneg (mul_nonneg (hw x) <| hv y) <| norm_nonneg <| f y) <| norm_nonneg <| g x) using 1; ring
    _ = E * (∑ x, w x * ‖g x‖) * (∑ y, v y * ‖f y‖) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlw hE) (weighted_l1_le_l2 v hv hvprob f)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) <| norm_nonneg _) <| by positivity

theorem product_reproduction_error (a b A B : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖A - a‖ ≤ ε) (hB : ‖B - b‖ ≤ ε) : ‖A * B - a * b‖ ≤ 3 * ε := by
  have hnA : ‖A‖ ≤ 1 + ε := by
    have hn : ‖A‖ ≤ ‖A - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (A - a) a
    linarith
  rw [show A * B - a * b = (A - a) * b + A * (B - b) by ring]
  exact le_trans
    (le_of_le_of_eq (norm_add_le _ _) <| by simp)
    <| le_trans
      (add_le_add
      (mul_le_mul hA hb (norm_nonneg _) hε)
      <| mul_le_mul hnA hB (norm_nonneg _) <| by linarith)
      <| by nlinarith

theorem finite_character_reproduction_error {γ : Type} [Fintype γ]
    (coeff a b A B : γ → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : ∀ c, ‖a c‖ ≤ 1) (hb : ∀ c, ‖b c‖ ≤ 1)
    (hA : ∀ c, ‖A c - a c‖ ≤ ε) (hB : ∀ c, ‖B c - b c‖ ≤ ε) :
    ‖(∑ c, coeff c * A c * B c) - ∑ c, coeff c * a c * b c‖ ≤
      3 * ε * (∑ c, ‖coeff c‖) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, 3 * ε * ‖coeff c‖ :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro c _
      rw [show coeff c * A c * B c - coeff c * a c * b c =
          coeff c * (A c * B c - a c * b c) by ring, norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (product_reproduction_error _ _ _ _ ε hε hε1 (ha c) (hb c) (hA c) <| hB c) <| norm_nonneg _
    _ = _ := Finset.mul_sum .. |>.symm

theorem kernel_multiplier_freeze {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (K : α → ℂ) (H : β → ℂ) (M phase : α → β → ℂ) (M₀ : ℂ)
    (E CA CB : ℝ) (hE : 0 ≤ E) (hCA : 0 ≤ CA)
    (hK : (∑ x, w x * ‖K x‖) ≤ CA) (hH : (∑ y, v y * ‖H y‖) ≤ CB)
    (hphase : ∀ x y, ‖phase x y‖ ≤ 1)
    (hM : ∀ x y, K x ≠ 0 → H y ≠ 0 → ‖M x y - M₀‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * K x * H y *
        (M x y - M₀) * phase x y‖ ≤ E * CA * CB := by
  calc
    _ ≤ ∑ x, ∑ y, E * (w x * ‖K x‖) * (v y * ‖H y‖) :=
      le_trans (norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun x _ => norm_sum_le _ _) (by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases hk : K x = 0
      · simp [hk]
      by_cases hh : H y = 0
      · simp [hh]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| hw x, abs_of_nonneg <| hv y]
      have hn : 0 ≤ w x * v y * ‖K x‖ * ‖H y‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw x) <| hv y) <| norm_nonneg _) <| norm_nonneg _
      convert (mul_le_mul
        (mul_le_mul_of_nonneg_left (hM x y hk hh) hn) (hphase x y)
        (norm_nonneg _) <| mul_nonneg hn hE) using 1; ring)
    _ ≤ _ :=
      le_of_eq_of_le (by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm) <| mul_le_mul (mul_le_mul_of_nonneg_left hK hE) hH
      (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) <| norm_nonneg _) <| mul_nonneg hE hCA

open Blueprint.Analytic

def integerBilinearConstant : ℝ :=
  Classical.choose <| integer_bilinear_proof 4 <| by norm_num

theorem integerBilinearConstant_pos : 0 < integerBilinearConstant :=
  Classical.choose_spec (integer_bilinear_proof 4 <| by norm_num) |>.1

section
variable {α β : Type} [Fintype α]

theorem sum_product_fibers [DecidableEq β]
    (P : α → β) (a : α → ℂ) (F : β → ℂ) :
    (∑ n ∈ Finset.univ.image P, (∑ x, if P x = n then a x else 0) * F n) =
      ∑ x, a x * F (P x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Collapse arbitrary ordered tests to finite integer-product coefficients;
normalization is not needed for this reduction. -/
theorem weighted_bilinear_reduction [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (P : α → ℤ) (R : β → ℤ) (f : α → ℂ) (g : β → ℂ)
    (U V N M θ η : ℝ) (u : ℤ) (r : ℕ) (H₁ H₂ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hθ : θ = (u : ℝ) / r + η) (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hP : ∀ x, N ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ N + 4 * U)
    (hR : ∀ y, M ≤ (R y : ℝ) ∧ (R y : ℝ) ≤ M + 4 * V)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hρ₁ : ∀ n ∈ Finset.univ.image P, (∑ x, if P x = n then w x else 0) ≤ H₁)
    (hρ₂ : ∀ n ∈ Finset.univ.image R, (∑ y, if R y = n then v y else 0) ≤ H₂) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)‖ ≤
        integerBilinearConstant * Real.sqrt H₁ * weightedFrameNorm w f *
          Real.sqrt H₂ * weightedFrameNorm v g *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  let K := integerBilinearConstant
  have hK := integerBilinearConstant_pos
  have hbil := Classical.choose_spec (integer_bilinear_proof 4 <| by norm_num) |>.2
  let a := fun n => ∑ x, if P x = n then (w x : ℂ) * f x else 0
  let b := fun n => ∑ y, if R y = n then (v y : ℂ) * g y else 0
  have hcollapse₁ := Erdos821.S34.Proofs.finite_collapse_l2 w hw P f
    (Finset.univ.image P) H₁ hH₁ hρ₁
  have hcollapse₂ := Erdos821.S34.Proofs.finite_collapse_l2 v hv R g
    (Finset.univ.image R) H₂ hH₂ hρ₂
  have hnorm₁ : Real.sqrt (∑ n ∈ Finset.univ.image P, ‖a n‖ ^ 2) ≤
      Real.sqrt H₁ * weightedFrameNorm w f := le_of_le_of_eq (Real.sqrt_le_sqrt hcollapse₁) <| by rw [Real.sqrt_mul hH₁]; rfl
  have hnorm₂ : Real.sqrt (∑ n ∈ Finset.univ.image R, ‖b n‖ ^ 2) ≤
      Real.sqrt H₂ * weightedFrameNorm v g := le_of_le_of_eq (Real.sqrt_le_sqrt hcollapse₂) <| by rw [Real.sqrt_mul hH₂]; rfl
  have hsum : (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)) =
      ∑ n ∈ Finset.univ.image P, ∑ t ∈ Finset.univ.image R,
        a n * b t * e (θ * n * t) := by
    symm
    calc
      _ = ∑ n ∈ Finset.univ.image P, ∑ y,
          a n * ((v y : ℂ) * g y) * e (θ * n * R y) := by
        apply Finset.sum_congr rfl
        intro n _
        simp only [mul_assoc <| a n]
        rw [← Finset.mul_sum]
        have ht := sum_product_fibers R (fun y => (v y : ℂ) * g y)
          fun t => e <| θ * n * t
        rw [show (∑ t ∈ Finset.univ.image R, b t * e (θ * n * t)) =
          ∑ y, (v y : ℂ) * g y * e (θ * n * R y) from ht]
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ y, ∑ x, (w x : ℂ) * f x *
          ((v y : ℂ) * g y * e (θ * P x * R y)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        simpa only [a, mul_assoc] using sum_product_fibers P
          (fun x => (w x : ℂ) * f x)
          fun n => (v y : ℂ) * g y * e (θ * n * R y)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
  rw [hsum]
  have hp' : ∀ n ∈ Finset.univ.image P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + 4 * U := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact hP x
  have hb := hbil U V N M θ η u r (Finset.univ.image P) (Finset.univ.image R)
    a b hU hV hr hu hθ hη hp' <| by
      intro n hn
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
      exact hR y
  have ht := hb.trans <| mul_le_mul_of_nonneg_right (by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hnorm₁ hK.le) hnorm₂
      <| Real.sqrt_nonneg _
    exact mul_nonneg hK.le <| mul_nonneg (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _) <| Real.sqrt_nonneg _
  convert ht using 1; ring

end

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ) (h ξ U : ℝ) (hh : 0 < h)
  (hh2 : h ≤ Real.log 2)
include hh hh2

theorem kernel_dyadic_localization (D X : ℕ) (hD : 0 < D) (hX : 0 < X)
    (hlo : U ≤ (X : ℝ)) (hhi : (X : ℝ) ≤ 2 * U)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    U / 2 ≤ (D : ℝ) ∧ (D : ℝ) ≤ 4 * U := by
  have hloc := abs_lt.mp <| kernel_log_localization G k Q h ξ hh D X hne
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hl : Real.log X - Real.log 2 ≤ Real.log D := by linarith [hloc.1]
  have hu : Real.log D ≤ Real.log X + Real.log 2 := by linarith [hloc.2]
  have hel := Real.exp_le_exp.mpr hl
  have heu := Real.exp_le_exp.mpr hu
  rw [Real.exp_sub, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at hel
  rw [Real.exp_add, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at heu
  constructor <;> linarith

theorem transpose_apply_dyadic_support
    (f : Tuple G k → ℂ) (hf : ∀ X, f X ≠ 0 → U ≤ (product G k X : ℝ) ∧ (product G k X : ℝ) ≤ 2 * U)
    (D : Tuple G k) (hne : cellTransposeApply G k Q h ξ f D ≠ 0) :
    U / 2 ≤ (product G k D : ℝ) ∧ (product G k D : ℝ) ≤ 4 * U := by
  obtain ⟨X, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hK : cellKernel G k Q h ξ (product G k D) (product G k X) ≠ 0 := by
    intro hz
    simp only [hz, zero_mul, mul_zero] at ht
    exact ht rfl
  have hF : f X ≠ 0 := by
    intro hz
    simp only [hz, mul_zero] at ht
    exact ht rfl
  exact kernel_dyadic_localization G k Q h ξ U hh hh2 _ _
    (tuple_product_pos G k D) (tuple_product_pos G k X) (hf X hF).1 (hf X hF).2 hK

end

theorem sum_quad_reorder {α β γ δ M : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Eq.trans
    (Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm) Finset.sum_comm)
    <| Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm) <| Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem transpose_kernel_pairing {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (K : α → α → ℂ) (H : β → β → ℂ)
    (f : β → ℂ) (g : α → ℂ) (phase : α → β → ℂ) :
    (∑ X, ∑ Y, (w X : ℂ) * (v Y : ℂ) * star (f Y) * g X *
      (∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) * K D X * H E Y * phase D E)) =
      ∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) *
        (∑ X, (w X : ℂ) * K D X * g X) *
        (∑ Y, (v Y : ℂ) * H E Y * star (f Y)) * phase D E := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_quad_reorder]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

theorem restricted_frame_norm_le {α : Type} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) (s : Finset α) :
    weightedFrameNorm (fun x : ↥s => w x.val) (fun x => f x.val) ≤ weightedFrameNorm w f := by
  unfold weightedFrameNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_coe_sort s fun x => w x * ‖f x‖ ^ 2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
    mul_nonneg (hw x) <| sq_nonneg _

section
variable {α β : Type} [Fintype α]

theorem restricted_fiber_mass_le [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (s : Finset α) (n : β) :
    (∑ x : ↥s, if P x.val = n then w x.val else 0) ≤
      ∑ x, if P x = n then w x else 0 := by
  rw [Finset.sum_coe_sort s fun x => if P x = n then w x else 0]
  apply Finset.sum_le_sum_of_subset_of_nonneg <| Finset.subset_univ _
  intro x _ _
  split_ifs
  · exact hw x
  · exact le_rfl

theorem bilinear_reduction_restricted [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (P : α → ℤ) (R : β → ℤ) (f : α → ℂ) (g : β → ℂ)
    (s : Finset α) (t : Finset β) (U V N M θ η : ℝ) (u : ℤ) (r : ℕ) (H₁ H₂ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hθ : θ = (u : ℝ) / r + η) (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hP : ∀ x ∈ s, N ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ N + 4 * U)
    (hR : ∀ y ∈ t, M ≤ (R y : ℝ) ∧ (R y : ℝ) ≤ M + 4 * V)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hρ₁ : ∀ n ∈ s.image P, (∑ x, if P x = n then w x else 0) ≤ H₁)
    (hρ₂ : ∀ n ∈ t.image R, (∑ y, if R y = n then v y else 0) ≤ H₂) :
    ‖∑ x ∈ s, ∑ y ∈ t, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)‖ ≤
      integerBilinearConstant * Real.sqrt H₁ * weightedFrameNorm w f *
        Real.sqrt H₂ * weightedFrameNorm v g *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  have hp (n : ℤ) (hn : n ∈ Finset.univ.image (fun x : ↥s => P x.val)) :
      (∑ x : ↥s, if P x.val = n then w x.val else 0) ≤ H₁ := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact restricted_fiber_mass_le w hw P s (P x.val) |>.trans
      <| hρ₁ _ <| Finset.mem_image_of_mem P x.property
  have hq (n : ℤ) (hn : n ∈ Finset.univ.image (fun y : ↥t => R y.val)) :
      (∑ y : ↥t, if R y.val = n then v y.val else 0) ≤ H₂ := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
    exact restricted_fiber_mass_le v hv R t (R y.val) |>.trans
      <| hρ₂ _ <| Finset.mem_image_of_mem R y.property
  have hb := weighted_bilinear_reduction
    (fun x : ↥s => w x.val) (fun y : ↥t => v y.val)
    (fun x => hw x.val) (fun y => hv y.val)
    (fun x => P x.val) (fun y => R y.val) (fun x => f x.val) (fun y => g y.val)
    U V N M θ η u r H₁ H₂ hU hV hr hu hθ hη
    (fun x => hP x.val x.property) (fun y => hR y.val y.property) hH₁ hH₂ hp hq
  have hs := restricted_frame_norm_le w hw f s
  have ht := restricted_frame_norm_le v hv g t
  have heq : (∑ x : ↥s, ∑ y : ↥t, (w x.val : ℂ) * (v y.val : ℂ) *
      f x.val * g y.val * e (θ * P x.val * R y.val)) =
      ∑ x ∈ s, ∑ y ∈ t, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y) := by
    rw [Finset.sum_coe_sort s fun x => ∑ y : ↥t, (w x : ℂ) * (v y.val : ℂ) *
      f x * g y.val * e (θ * P x * R y.val)]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_coe_sort t fun y => (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)
  change ‖∑ x : ↥s, ∑ y : ↥t, (w x.val : ℂ) * (v y.val : ℂ) *
      f x.val * g y.val * e (θ * P x.val * R y.val)‖ ≤ _ at hb
  rw [heq] at hb
  apply hb.trans
  have hbase : 0 ≤ integerBilinearConstant * Real.sqrt H₁ :=
    mul_nonneg integerBilinearConstant_pos.le <| Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hbase) <| Real.sqrt_nonneg H₂) ht (Real.sqrt_nonneg _) <| mul_nonneg (mul_nonneg hbase <| Real.sqrt_nonneg _) <| Real.sqrt_nonneg _)
    <| Real.sqrt_nonneg _

end

variable (G : PrimeGroups)

theorem atom_cap_on_range (k : Fin G.size → ℕ)
    (s : Finset <| Tuple G k) (U H : ℝ) (hU : 0 < U) (hH : 0 ≤ H)
    (hlo : ∀ z ∈ s, U / 2 ≤ (product G k z : ℝ))
    (hρ : ∀ n : ℕ, 0 < n → rho G k n ≤ H / n) :
    ∀ n ∈ s.image fun z => (product G k z : ℤ),
      (∑ z, if (product G k z : ℤ) = n then tupleWeight G k z else 0) ≤ 2 * H / U := by
  intro n hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  rw [show (∑ D, if (product G k D : ℤ) = (product G k z : ℤ) then tupleWeight G k D else 0) =
      rho G k (product G k z) by
    simp only [rho, Int.natCast_inj]]
  exact le_trans
    (hρ _ <| tuple_product_pos G k z)
    <| le_of_le_of_eq (div_le_div_of_nonneg_left hH (by linarith) <| hlo z hz) <| by field_simp

section
variable (a b : Fin G.size → ℕ)

theorem probability_bilinear_dyads
    (s : Finset <| Tuple G a) (t : Finset <| Tuple G b)
    (f : Tuple G a → ℂ) (g : Tuple G b → ℂ) (U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hs : ∀ z ∈ s, U / 2 ≤ (product G a z : ℝ) ∧ (product G a z : ℝ) ≤ 4 * U)
    (ht : ∀ z ∈ t, V / 2 ≤ (product G b z : ℝ) ∧ (product G b z : ℝ) ≤ 4 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n) :
    ‖∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ *
        e (θ * product G a X * product G b Y)‖ ≤
      integerBilinearConstant * Real.sqrt (2 * H / U) * tupleNorm G a f *
        Real.sqrt (2 * H / V) * tupleNorm G b g *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  have hUp : 0 < U := by linarith
  have hVp : 0 < V := by linarith
  let f' := fun X => f X * mellin (product G a X) ζ
  let g' := fun Y => g Y * mellin (product G b Y) ζ
  have hwa := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwb := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have hp (z : Tuple G a) (hz : z ∈ s) :
      U / 2 ≤ ((product G a z : ℤ) : ℝ) ∧ ((product G a z : ℤ) : ℝ) ≤ U / 2 + 4 * U := by
    norm_cast
    constructor
    · exact hs z hz |>.1
    · linarith [(hs z hz).2]
  have hq (z : Tuple G b) (hz : z ∈ t) :
      V / 2 ≤ ((product G b z : ℤ) : ℝ) ∧ ((product G b z : ℤ) : ℝ) ≤ V / 2 + 4 * V := by
    norm_cast
    constructor
    · exact ht z hz |>.1
    · linarith [(ht z hz).2]
  have hb := bilinear_reduction_restricted (tupleWeight G a) (tupleWeight G b) hwa hwb
    (fun X => (product G a X : ℤ)) (fun Y => (product G b Y : ℤ)) f' g' s t
    U V (U / 2) (V / 2) θ η u r (2 * H / U) (2 * H / V)
    hU hV hr hu hθ hη hp hq (by positivity) (by positivity)
    (atom_cap_on_range G a s U H hUp hH (fun z hz => hs z hz |>.1) hρa)
    <| atom_cap_on_range G b t V H hVp hH (fun z hz => ht z hz |>.1) hρb
  have heq : (∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
      f' X * g' Y * e (θ * (product G a X : ℤ) * (product G b Y : ℤ))) =
      ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ *
        e (θ * product G a X * product G b Y) := by
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    have hX : (0 : ℝ) < product G a X := by exact_mod_cast tuple_product_pos G a X
    have hY : (0 : ℝ) < product G b Y := by exact_mod_cast tuple_product_pos G b Y
    simp only [f', g', Erdos821.P5Core.mellin_mul _ _ ζ hX hY, Int.cast_natCast]
    ring
  rw [heq] at hb
  have hf : weightedFrameNorm (tupleWeight G a) f' = tupleNorm G a f := by
    simp only [weightedFrameNorm, tupleNorm, f', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
  rwa [hf, show weightedFrameNorm (tupleWeight G b) g' = tupleNorm G b g by
    simp only [weightedFrameNorm, tupleNorm, g', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]] at hb

def tuplePhase (θ ζ : ℝ)
    (X : Tuple G a) (Y : Tuple G b) : ℂ :=
  mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y)

end

theorem tuple_norm_nonneg (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) :
    0 ≤ tupleNorm G k f := Real.sqrt_nonneg _

theorem supported_tuple_bilinear (a b : Fin G.size → ℕ)
    (f : Tuple G a → ℂ) (g : Tuple G b → ℂ) (U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hf : ∀ X, f X ≠ 0 → U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U)
    (hg : ∀ Y, g Y ≠ 0 → V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n) :
    ‖expect G a fun X => expect G b fun Y => f X * g Y * tuplePhase G a b θ ζ X Y‖ ≤
      4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) *
        tupleNorm G a f * tupleNorm G b g := by
  let s := Finset.univ.filter (f · ≠ 0)
  let t := Finset.univ.filter (g · ≠ 0)
  have hs (X : Tuple G a) (hX : X ∈ s) := hf X (Finset.mem_filter.mp hX).2
  have ht (Y : Tuple G b) (hY : Y ∈ t) := hg Y (Finset.mem_filter.mp hY).2
  have hb := probability_bilinear_dyads G a b s t f g U V H θ η ζ u r
    hU hV hH hr hu hθ hη hs ht hρa hρb
  have heq : expect G a (fun X => expect G b fun Y => f X * g Y * tuplePhase G a b θ ζ X Y) =
      ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
    unfold expect tuplePhase
    simp only [Finset.mul_sum]
    symm
    calc
      _ = ∑ X ∈ s, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
          f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
        apply Finset.sum_congr rfl
        intro X _
        apply Finset.sum_subset <| Finset.filter_subset _ _
        intro Y _ hn
        simp [show g Y = 0 by simpa [t] using hn]
      _ = ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
          f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
        apply Finset.sum_subset <| Finset.filter_subset _ _
        intro X _ hn
        simp [show f X = 0 by simpa [s] using hn]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro X _
        apply Finset.sum_congr rfl
        intro Y _
        ring
  rw [heq]
  apply hb.trans
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bilinear_scale_sqrt_bound U V r H (by linarith) (by linarith)
        (by exact_mod_cast hr) hH) integerBilinearConstant_pos.le) <| tuple_norm_nonneg G a f)
        <| tuple_norm_nonneg G b g
  convert hm using 1 <;> ring

end Erdos821.S34Core
