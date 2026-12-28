module

public import Erdos821.P3Clean.ActionLifting

/-! Kernel formulation of the finite weighted action norm bridge. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {α G V : Type*}

def controlledKernel [Fintype G]
    (H : α → α → G → ℂ) (act : G → V ≃ V) (a b : α × V)  :=
  ∑ r : G, if act r a.2 = b.2 then H a.1 b.1 r else 0

variable [Fintype α]

theorem controlledKernel_form [Fintype G] [Fintype V]
    (mass : α → ℝ) (weight : V → ℝ) (H) (act)
    (f g : α × V → ℂ) :
    ∑ a : α × V, ∑ b : α × V,
      (mass a.1 * weight a.2 : ℝ) * star (f a) * controlledKernel H act a b * g b =
      ∑ a : α, ∑ b : α, ∑ r : G, ∑ v : V,
        (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b r * g (b, act r v)) := by
  have he (a : α × V) :
      ∑ b : α × V, (mass a.1 * weight a.2 : ℝ) * star (f a) * controlledKernel H act a b * g b =
      (mass a.1 * weight a.2 : ℝ) * star (f a) *
        ∑ b : α, ∑ r : G, H a.1 b r * g (b, act r a.2) := by
    rw [← show ∑ b : α × V, controlledKernel H act a b * g b = ∑ b : α, ∑ r : G, H a.1 b r * g (b, act r a.2) by
        classical
        simp only [Fintype.sum_prod_type, controlledKernel, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
        simp]
    simp only [Finset.mul_sum]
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

theorem normBound_controlledKernel [AddCommGroup G]
    [Fintype G] [Fintype V] (mass) (weight : V → ℝ)
    (act : G → V ≃ V) (hw : ∀ r v, weight (act r v) = weight v)
    (hact : ∀ r d v, act (r + d) v = act d (act r v))
    (H) (C)
    (hm : ∀ a, 0 ≤ mass a) (hw0 : ∀ v, 0 ≤ weight v) (hC : 0 ≤ C)
    (hH : ∀ psi, NormBound mass (fourierFibre H psi) C) :
    NormBound (fun a : α × V => mass a.1 * weight a.2) (controlledKernel H act) C := by
  apply (normBound_iff_univ _ _ _).mpr
  intro f g
  rw [controlledKernel_form]
  have h := weighted_fibre_forms_bound _ weight
    (fun _ => translationLift H) C (fun p => hm p.1) hw0 hC (fun _ => by
        classical
        apply (normBound_iff_univ _ _ _).mpr
        intro f g
        have h := sum_fibre_forms_bound mass (fourierFibre H) C hm hC hH
          (fun ψ a => finiteFourier (fun r => f (a, r)) ψ)
          (fun ψ a => finiteFourier (fun r => g (a, r)) ψ)
        rw [weighted_fourier_form, weighted_fourier_parseval, weighted_fourier_parseval] at h
        simp only [norm_mul, Complex.norm_natCast] at h
        have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
        rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le] at h
        have hr : Real.sqrt (Fintype.card G : ℝ) ^ 2 = (Fintype.card G : ℝ) :=
          Real.sq_sqrt hn.le
        have heq (U V : ℝ) : C * (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt U) *
            (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt V) =
            (Fintype.card G : ℝ) * (C * Real.sqrt U * Real.sqrt V) := by
          grind
        rw [heq] at h
        have hh := le_of_mul_le_mul_left h hn
        rw [translationLift_form]
        simpa only [Fintype.sum_prod_type] using hh)
    (fun v p => f (p.1, act p.2 v)) (fun v p => g (p.1, act p.2 v))
  rw [show ∑ v : V, (weight v : ℂ) * ∑ p : α × G, ∑ q : α × G, (mass p.1 : ℂ) * star (f (p.1, act p.2 v)) * translationLift H p q * g (q.1, act q.2 v) = (Fintype.card G : ℂ) * ∑ a : α, ∑ b : α, ∑ d : G, ∑ v : V, (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v)) by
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
        (fun v => (mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v)),
    orbit_energy mass weight act hw f, orbit_energy mass weight act hw g] at h
  simp only [norm_mul, Complex.norm_natCast] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le] at h
  have heq (U V : ℝ) : C * (Real.sqrt (Fintype.card G) * Real.sqrt U) *
      (Real.sqrt (Fintype.card G) * Real.sqrt V) =
      Fintype.card G * (C * Real.sqrt U * Real.sqrt V) := by
    grind
  rw [heq] at h
  nlinarith
