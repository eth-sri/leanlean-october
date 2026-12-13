module

public import Erdos821.S2.PhysicalCompatibility
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Schur control by a finite mixture of reversible probability transition laws. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph Erdos821.S2Core

theorem normBound_probability_mixture {α δ : Type*} [Fintype α] [Fintype δ]
    (mass : α → ℝ) (R : δ → α → α → ℝ) (amplitude : δ → ℝ) (K : α → α → ℂ)
    (hm : ∀ a, 0 ≤ mass a) (hR : ∀ d a b, 0 ≤ R d a b)
    (ha : ∀ d, 0 ≤ amplitude d)
    (hrow : ∀ d a, (∑ b, R d a b) = 1)
    (hrev : ∀ d a b, mass a * R d a b = mass b * R d b a)
    (hK : ∀ a b, ‖K a b‖ ≤ ∑ d, amplitude d * R d a b) :
    NormBound mass K <| ∑ d, amplitude d := by
  have hC : 0 ≤ ∑ d, amplitude d := Finset.sum_nonneg fun d _ => ha d
  have hb := finite_support_schur mass (fun _ => 1) K
    (∑ d, amplitude d) (∑ d, amplitude d) hm (fun _ => zero_lt_one) hC hC
  have hr (a : α) (t : Finset α) : ∑ b ∈ t, ‖K a b‖ * (1 : ℝ) ≤ (∑ d, amplitude d) * 1 := by
    simp only [mul_one]
    calc
      _ ≤ ∑ b ∈ t, ∑ d, amplitude d * R d a b := Finset.sum_le_sum fun b _ => hK a b
      _ ≤ ∑ b, ∑ d, amplitude d * R d a b :=
        Finset.sum_le_univ_sum_of_nonneg fun b => Finset.sum_nonneg fun d _ => mul_nonneg (ha d) <| hR d a b
      _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hrow, mul_one]
  have hc (b : α) (s : Finset α) :
      ∑ a ∈ s, mass a * ‖K a b‖ * 1 ≤ (∑ d, amplitude d) * mass b * 1 := by
    simp only [mul_one]
    calc
      _ ≤ ∑ a ∈ s, mass a * ∑ d, amplitude d * R d a b :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hK a b) <| hm a
      _ ≤ ∑ a, mass a * ∑ d, amplitude d * R d a b :=
        Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hm a)
          <| Finset.sum_nonneg fun d _ => mul_nonneg (ha d) <| hR d a b
      _ = ∑ d, amplitude d * (mass b * ∑ a, R d b a) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        grind
      _ = _ := by simp only [hrow, mul_one, Finset.sum_mul]
  simpa only [Real.sqrt_mul_self hC] using hb hr hc

end

/-! Contractions in the finite-support formulation of the clean norm. -/

section
open Erdos821.Blueprint.Graph

section
variable {α : Type*}

section
variable {mass : α → ℝ} {K : α → α → ℂ}

theorem normBound_mono
    {C D : ℝ} (hK : NormBound mass K C) (hCD : C ≤ D) : NormBound mass K D := fun s t f g => hK s t f g |>.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD <| Real.sqrt_nonneg _) <| Real.sqrt_nonneg _

theorem normBound_mul_endpoints
    {C : ℝ} (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C) (hK : NormBound mass K C)
    (u v : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    NormBound mass (fun a b => u a * K a b * v b) C := by
  intro s t f g
  have hf : (∑ a ∈ s, mass a * ‖star (u a) * f a‖ ^ 2) ≤
      ∑ a ∈ s, mass a * ‖f a‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ <| hm a
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [norm_mul, norm_star, one_mul] using
      mul_le_mul_of_nonneg_right (hu a) <| norm_nonneg <| f a
  have hg : (∑ b ∈ t, mass b * ‖v b * g b‖ ^ 2) ≤
      ∑ b ∈ t, mass b * ‖g b‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ <| hm b
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [norm_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hv b) <| norm_nonneg <| g b
  have h := hK s t (fun a => star (u a) * f a) fun b => v b * g b
  simp only [star_mul, star_star] at h
  have heq : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * (star (f a) * u a) * K a b * (v b * g b)) =
      ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * (u a * K a b * v b) * g b := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [heq] at h
  exact h.trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) hC)
    (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
    <| mul_nonneg hC <| Real.sqrt_nonneg _

end

theorem normBound_iff_univ [Fintype α] (mass : α → ℝ)
    (K : α → α → ℂ) (C : ℝ) : NormBound mass K C ↔
      ∀ f g : α → ℂ,
        ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
          C * Real.sqrt (∑ a, mass a * ‖f a‖ ^ 2) *
            Real.sqrt (∑ b, mass b * ‖g b‖ ^ 2) := by
  classical
  constructor
  · intro h f g
    apply h
  · intro h s t f g
    simpa [apply_ite, ite_pow, mul_ite, ite_mul, Finset.sum_ite_mem] using (h (fun a => if a ∈ s then f a else 0)
      fun b => if b ∈ t then g b else 0)

end

theorem sum_fibre_forms_bound {α β : Type*} [Fintype α] [Fintype β]
    (mass : α → ℝ) (K : β → α → α → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ ∑ a, mass a * ‖f j a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hm a) <| sq_nonneg _
  have hg (j : β) : 0 ≤ ∑ b, mass b * ‖g j b‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hm b) <| sq_nonneg _
  calc
    _ ≤ ∑ j, C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) :=
      le_trans (norm_sum_le _ _) <| by
      bound
    _ = C * ∑ j, Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC

end

/-! The weighted adjoint has the same finite-support norm bound. -/

section
open Erdos821.Blueprint.Graph

variable {α : Type*} (mass : α → ℝ) (K : α → α → ℂ)

def weightedAdjoint (a b : α) : ℂ :=
  ((mass b / mass a : ℝ) : ℂ) * star (K b a)

theorem normBound_weightedAdjoint
    (C : ℝ) (hm : ∀ a, mass a ≠ 0) (hK : NormBound mass K C) :
    NormBound mass (weightedAdjoint mass K) C := by
  intro s t f g
  have h := hK t s g f
  have hform : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * star (f a) * weightedAdjoint mass K a b * g b) =
      star (∑ b ∈ t, ∑ a ∈ s, (mass b : ℂ) * star (g b) * K b a * f a) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    unfold weightedAdjoint
    simp only [Complex.ofReal_div, Complex.star_def]
    simp only [starRingEnd_apply]
    field_simp [Complex.ofReal_ne_zero.mpr <| hm a]
  rw [hform, norm_star]
  linarith

end

/-! Unitary square-root density identification in the finite-support norm. -/

section
open Erdos821.Blueprint.Graph

def densityNormalizedKernel {α : Type*} (density : α → ℝ) (K : α → α → ℂ) (a b : α) : ℂ :=
  (Real.sqrt <| density a : ℂ) / (Real.sqrt <| density b : ℂ) * K a b

theorem normBound_density_identification {α : Type*} (mass density : α → ℝ)
    (K : α → α → ℂ) (C : ℝ) (hd : ∀ a, 0 < density a)
    (hK : NormBound mass (densityNormalizedKernel density K) C) :
    NormBound (fun a => mass a * density a) K C := by
  intro s t f g
  have hs (a : α) := hd a |>.le
  have hnorm (a : α) (z : ℂ) : ‖(Real.sqrt <| density a : ℂ) * z‖ ^ 2 = density a * ‖z‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt <| hs a]
  have h := hK s t (fun a => (Real.sqrt <| density a : ℂ) * f a)
    fun b => (Real.sqrt <| density b : ℂ) * g b
  have hentry (a b : α) :
      (mass a : ℂ) * star ((Real.sqrt <| density a : ℂ) * f a) *
        densityNormalizedKernel density K a b * ((Real.sqrt <| density b : ℂ) * g b) =
      (mass a * density a : ℝ) * star (f a) * K a b * g b := by
    have hb : (Real.sqrt <| density b : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr <| ne_of_gt <| Real.sqrt_pos.mpr <| hd b
    have ha : (Real.sqrt <| density a : ℂ) ^ 2 = (density a : ℂ) := by
      exact_mod_cast Real.sq_sqrt <| hs a
    simp only [densityNormalizedKernel, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
    simp only [starRingEnd_apply]
    field_simp [hb]
    trans (mass a : ℂ) * (Real.sqrt <| density a : ℂ) ^ 2 * star (f a) * K a b * g b
    · ring
    · rw [ha]; ring
  grind

end

/-! Finite Fourier identities for the residue translations of a clean edge. -/

section
attribute [local instance] Classical.propDecidable
variable {G : Type*} [AddCommGroup G] [Fintype G]

def finiteFourier (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ r : G, star (ψ r) * f r

theorem character_orthogonality (r s : G) :
    (∑ ψ : AddChar G ℂ, ψ r * star (ψ s)) =
      if r = s then (Fintype.card G : ℂ) else 0 := by
  classical
  simp_rw [Complex.star_def, ← AddChar.inv_apply_eq_conj,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  simpa only [← sub_eq_add_neg, sub_eq_zero] using AddChar.sum_apply_eq_ite <| r - s

theorem finiteFourier_inner (f g : G → ℂ) :
    (∑ ψ : AddChar G ℂ, star (finiteFourier f ψ) * finiteFourier g ψ) =
      (Fintype.card G : ℂ) * ∑ r : G, star (f r) * g r := by
  classical
  simp only [finiteFourier, star_sum, star_mul, star_star]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    _ =
        ∑ r : G, ∑ s : G, star (f r) * g s *
          ∑ ψ : AddChar G ℂ, ψ r * star (ψ s) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      ring
    _ = _ := by
      simp only [character_orthogonality, mul_ite, mul_zero]
      simp [mul_comm, mul_left_comm]

section
variable (f : G → ℂ)

theorem finiteFourier_parseval :
    (∑ ψ : AddChar G ℂ, ‖finiteFourier f ψ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ r : G, ‖f r‖ ^ 2 := by
  have h := finiteFourier_inner f f
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_natCast] at h
  exact_mod_cast h

theorem finiteFourier_translate (d : G) (ψ : AddChar G ℂ) :
    finiteFourier (fun r => f <| r + d) ψ = ψ d * finiteFourier f ψ := by
  classical
  unfold finiteFourier
  have h (r : G) : star (ψ r) * f (r + d) =
      ψ d * (star (ψ <| r + d) * f (r + d)) := by
    rw [AddChar.map_add_eq_mul, star_mul]
    trans ψ d * star (ψ d) * (star (ψ r) * f (r + d))
    · rw [show ψ d * star (ψ d) = 1 by
        simp [Complex.mul_conj', ψ.norm_apply], one_mul]
    · ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight d)
    (fun r => star (ψ <| r + d) * f (r + d))
    (fun r => star (ψ r) * f r) fun _ => rfl

end

theorem finiteFourier_convolution (H g : G → ℂ) (ψ : AddChar G ℂ) :
    finiteFourier (fun r => ∑ d : G, H d * g (r + d)) ψ =
      (∑ d : G, H d * ψ d) * finiteFourier g ψ := by
  classical
  change (∑ r : G, star (ψ r) * ∑ d : G, H d * g (r + d)) = _
  rw [Finset.sum_mul]
  conv_lhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [show (∑ r : G, star (ψ r) * (H d * g (r + d))) =
      H d * finiteFourier (fun r => g <| r + d) ψ by
    simp only [finiteFourier, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring, finiteFourier_translate]
  ring

theorem finiteFourier_convolution_form (H f g : G → ℂ) :
    (∑ ψ : AddChar G ℂ,
      star (finiteFourier f ψ) * (∑ d : G, H d * ψ d) * finiteFourier g ψ) =
      (Fintype.card G : ℂ) *
        ∑ r : G, ∑ d : G, star (f r) * H d * g (r + d) := by
  have h := finiteFourier_inner f fun r => ∑ d : G, H d * g (r + d)
  simp only [finiteFourier_convolution, Finset.mul_sum] at h
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

end

/-! A finite residue translation lift preserves a uniform Fourier-fibre norm. -/

section
open Erdos821.Blueprint.Graph
variable {α G : Type*} [Fintype α] [AddCommGroup G] [Fintype G]

section
variable (H : α → α → G → ℂ)

def fourierFibre (ψ : AddChar G ℂ) (a b : α) : ℂ :=
  ∑ d : G, H a b d * ψ d

def translationLift (a b : α × G) : ℂ :=
  H a.1 b.1 <| b.2 - a.2

end

variable (mass : α → ℝ)

theorem weighted_fourier_parseval (f : α × G → ℂ) :
    (∑ ψ : AddChar G ℂ, ∑ a : α,
      mass a * ‖finiteFourier (fun r => f (a, r)) ψ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ a : α, ∑ r : G, mass a * ‖f (a, r)‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, finiteFourier_parseval, ← Finset.mul_sum]
  ring

variable (H : α → α → G → ℂ)

section
variable (f g : α × G → ℂ)

theorem weighted_fourier_form :
    (∑ ψ : AddChar G ℂ, ∑ a : α, ∑ b : α,
      (mass a : ℂ) * star (finiteFourier (fun r => f (a, r)) ψ) *
        fourierFibre H ψ a b * finiteFourier (fun r => g (b, r)) ψ) =
      (Fintype.card G : ℂ) * ∑ a : α, ∑ b : α, ∑ r : G, ∑ d : G,
        (mass a : ℂ) * star (f (a, r)) * H a b d * g (b, r + d) := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (mass a : ℂ) * ∑ ψ : AddChar G ℂ,
        star (finiteFourier (fun r => f (a, r)) ψ) *
          (∑ d : G, H a b d * ψ d) * finiteFourier (fun r => g (b, r)) ψ := by
      simp only [fourierFibre, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (mass a : ℂ) * ((Fintype.card G : ℂ) * ∑ r : G, ∑ d : G,
        star (f (a, r)) * H a b d * g (b, r + d)) := by
      rw [finiteFourier_convolution_form]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem translationLift_form :
    (∑ a : α × G, ∑ b : α × G,
      (mass a.1 : ℂ) * star (f a) * translationLift H a b * g b) =
      ∑ a : α, ∑ b : α, ∑ r : G, ∑ d : G,
        (mass a : ℂ) * star (f (a, r)) * H a b d * g (b, r + d) := by
  classical
  simp only [Fintype.sum_prod_type, translationLift]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  symm
  apply Fintype.sum_equiv <| Equiv.addLeft r
  intro d
  simp

end

theorem normBound_translationLift (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hH : ∀ ψ : AddChar G ℂ, NormBound mass (fourierFibre H ψ) C) :
    NormBound (mass ·.1) (translationLift H) C := by
  classical
  apply normBound_iff_univ _ _ _ |>.mpr
  intro f g
  have h := sum_fibre_forms_bound mass (fourierFibre H) C hm hC hH
    (fun ψ a => finiteFourier (fun r => f (a, r)) ψ)
    fun ψ a => finiteFourier (fun r => g (a, r)) ψ
  rw [weighted_fourier_form, weighted_fourier_parseval, weighted_fourier_parseval] at h
  simp only [norm_mul, Complex.norm_natCast] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le] at h
  have heq (U V : ℝ) : C * (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt U) *
      (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt V) =
      (Fintype.card G : ℝ) * (C * Real.sqrt U * Real.sqrt V) := by
    trans Real.sqrt (Fintype.card G : ℝ) ^ 2 *
          (C * Real.sqrt U * Real.sqrt V)
    · ring
    · rw [Real.sq_sqrt hn.le]
  rw [heq] at h
  have hh := le_of_mul_le_mul_left h hn
  rw [translationLift_form]
  simpa only [Fintype.sum_prod_type] using hh

end

/-! Transferring from the regular translation representation to finite weighted orbits. -/

section
open Erdos821.Blueprint.Graph

theorem weighted_fibre_forms_bound {α β : Type*} [Fintype α] [Fintype β]
    (mass : α → ℝ) (weight : β → ℝ) (K : β → α → α → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ j, 0 ≤ weight j) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, (weight j : ℂ) *
      ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, weight j * ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, weight j * ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ weight j * ∑ a, mass a * ‖f j a‖ ^ 2 :=
    mul_nonneg (hw j) <| Finset.sum_nonneg fun a _ => mul_nonneg (hm a) <| sq_nonneg _
  have hg (j : β) : 0 ≤ weight j * ∑ b, mass b * ‖g j b‖ ^ 2 :=
    mul_nonneg (hw j) <| Finset.sum_nonneg fun b _ => mul_nonneg (hm b) <| sq_nonneg _
  have hscale (j : β) (U V : ℝ) : weight j * (C * Real.sqrt U * Real.sqrt V) =
      C * (Real.sqrt (weight j * U) * Real.sqrt (weight j * V)) := by
    rw [Real.sqrt_mul <| hw j, Real.sqrt_mul <| hw j]
    trans C * ((Real.sqrt <| weight j) ^ 2 * (Real.sqrt U * Real.sqrt V))
    · rw [Real.sq_sqrt <| hw j]; ring
    · ring
  calc
    _ ≤ ∑ j, weight j *
        ‖∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ :=
      le_of_le_of_eq (norm_sum_le _ _) <| by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| hw _]
    _ ≤ ∑ j, weight j * (C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2)) := by
      bound
    _ = C * ∑ j, Real.sqrt (weight j * ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (weight j * ∑ b, mass b * ‖g j b‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact hscale j _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC

section
variable {G V : Type*} [Fintype G] [Fintype V] (act : G → V ≃ V) (weight : V → ℝ)
  (hw : ∀ r v, weight (act r v) = weight v)
include hw

theorem weighted_orbit_sum_real (f : V → ℝ) :
    (∑ v : V, ∑ r : G, weight v * f (act r v)) =
      (Fintype.card G : ℝ) * ∑ v : V, weight v * f v := by
  rw [Finset.sum_comm]
  have h (r : G) : (∑ v : V, weight v * f (act r v)) = ∑ v : V, weight v * f v := by
    simpa only [hw] using (Equiv.sum_comp (act r) fun v => weight v * f v)
  simp [*]

theorem weighted_orbit_sum_complex (f : V → ℂ) :
    (∑ v : V, ∑ r : G, (weight v : ℂ) * f (act r v)) =
      (Fintype.card G : ℂ) * ∑ v : V, (weight v : ℂ) * f v := by
  rw [Finset.sum_comm]
  have h (r : G) : (∑ v : V, (weight v : ℂ) * f (act r v)) =
      ∑ v : V, (weight v : ℂ) * f v := by
    simpa only [hw] using (Equiv.sum_comp (act r) fun v => (weight v : ℂ) * f v)
  simp [*]

end

variable {α G V : Type*} [Fintype α]

theorem orbit_energy [Fintype G] [Fintype V]
    (mass : α → ℝ) (weight : V → ℝ) (act : G → V ≃ V)
    (hw : ∀ r v, weight (act r v) = weight v) (f : α × V → ℂ) :
    (∑ v : V, weight v * ∑ p : α × G, mass p.1 * ‖f (p.1, act p.2 v)‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ p : α × V, mass p.1 * weight p.2 * ‖f p‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ =
        ∑ a : α, (Fintype.card G : ℝ) * ∑ v : V, weight v * (mass a * ‖f (a, v)‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      exact weighted_orbit_sum_real act weight hw fun v => mass a * ‖f (a, v)‖ ^ 2
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro v _
      ring

variable [AddCommGroup G] [Fintype G] [Fintype V] (mass : α → ℝ) (weight : V → ℝ)
  (act : G → V ≃ V) (hw : ∀ r v, weight (act r v) = weight v)
  (hact : ∀ r d v, act (r + d) v = act d (act r v)) (H : α → α → G → ℂ)
include hw hact

theorem orbit_regular_form (f g : α × V → ℂ) :
    (∑ v : V, (weight v : ℂ) *
      ∑ p : α × G, ∑ q : α × G,
        (mass p.1 : ℂ) * star (f (p.1, act p.2 v)) * translationLift H p q *
          g (q.1, act q.2 v)) =
      (Fintype.card G : ℂ) * ∑ a : α, ∑ b : α, ∑ d : G, ∑ v : V,
        (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v)) := by
  classical
  simp only [translationLift_form, hact, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs =>
    arg 2
    ext v
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simpa only [Finset.mul_sum] using weighted_orbit_sum_complex act weight hw
    fun v => (mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v)

theorem controlled_translation_form_bound (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw0 : ∀ v, 0 ≤ weight v) (hC : 0 ≤ C)
    (hH : ∀ ψ : AddChar G ℂ, NormBound mass (fourierFibre H ψ) C)
    (f g : α × V → ℂ) :
    ‖∑ a : α, ∑ b : α, ∑ d : G, ∑ v : V,
      (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v))‖ ≤
      C * Real.sqrt (∑ p : α × V, mass p.1 * weight p.2 * ‖f p‖ ^ 2) *
        Real.sqrt (∑ p : α × V, mass p.1 * weight p.2 * ‖g p‖ ^ 2) := by
  have hreg := normBound_translationLift mass H C hm hC hH
  have h := weighted_fibre_forms_bound (fun p : α × G => mass p.1) weight
    (fun _ => translationLift H) C (fun p => hm p.1) hw0 hC (fun _ => hreg)
    (fun v p => f (p.1, act p.2 v)) fun v p => g (p.1, act p.2 v)
  rw [orbit_regular_form mass weight act hw hact H f g,
    orbit_energy mass weight act hw f, orbit_energy mass weight act hw g] at h
  simp only [norm_mul, Complex.norm_natCast] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le] at h
  have heq (U V : ℝ) : C * (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt U) *
      (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt V) =
      (Fintype.card G : ℝ) * (C * Real.sqrt U * Real.sqrt V) := by
    calc
      _ = Real.sqrt (Fintype.card G : ℝ) ^ 2 *
          (C * Real.sqrt U * Real.sqrt V) := by ring
      _ = _ := by simp
  rw [heq] at h
  exact le_of_mul_le_mul_left h hn

end

/-! Kernel formulation of the finite weighted action norm bridge. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

variable {α G V : Type*}

def controlledKernel [Fintype G]
    (H : α → α → G → ℂ) (act : G → V ≃ V) (a b : α × V) : ℂ :=
  ∑ r : G, if act r a.2 = b.2 then H a.1 b.1 r else 0

variable [Fintype α]

section
variable [Fintype G] [Fintype V] (mass : α → ℝ) (weight : V → ℝ) (H : α → α → G → ℂ)
  (act : G → V ≃ V)

theorem controlledKernel_row (g : α × V → ℂ) (a : α × V) :
    (∑ b : α × V, controlledKernel H act a b * g b) =
      ∑ b : α, ∑ r : G, H a.1 b r * g (b, act r a.2) := by
  classical
  simp only [Fintype.sum_prod_type, controlledKernel, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp

theorem controlledKernel_form (f g : α × V → ℂ) :
    (∑ a : α × V, ∑ b : α × V,
      (mass a.1 * weight a.2 : ℝ) * star (f a) * controlledKernel H act a b * g b) =
      ∑ a : α, ∑ b : α, ∑ r : G, ∑ v : V,
        (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b r * g (b, act r v)) := by
  have he (a : α × V) :
      (∑ b : α × V, (mass a.1 * weight a.2 : ℝ) * star (f a) * controlledKernel H act a b * g b) =
      (mass a.1 * weight a.2 : ℝ) * star (f a) *
        ∑ b : α, ∑ r : G, H a.1 b r * g (b, act r a.2) := by
    rw [← controlledKernel_row H act g a]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [he, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro v _
  simp only [Complex.ofReal_mul]
  ring

end

theorem normBound_controlledKernel [AddCommGroup G]
    [Fintype G] [Fintype V] (mass : α → ℝ) (weight : V → ℝ)
    (act : G → V ≃ V) (hw : ∀ r v, weight (act r v) = weight v)
    (hact : ∀ r d v, act (r + d) v = act d (act r v))
    (H : α → α → G → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw0 : ∀ v, 0 ≤ weight v) (hC : 0 ≤ C)
    (hH : ∀ psi : AddChar G ℂ, NormBound mass (fourierFibre H psi) C) :
    NormBound (fun a : α × V => mass a.1 * weight a.2) (controlledKernel H act) C := by
  apply normBound_iff_univ _ _ _ |>.mpr
  intro f g
  rw [controlledKernel_form]
  apply controlled_translation_form_bound <;> assumption

end Erdos821.P3Clean
