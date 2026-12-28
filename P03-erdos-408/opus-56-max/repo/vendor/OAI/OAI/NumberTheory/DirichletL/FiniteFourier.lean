module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ByContra
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public noncomputable section

namespace OAI.SevenEighths.FiniteFourier

variable {R : Type*} [CommRing R] [Fintype R]

def IsPrimitiveOnIdeals (χ : MulChar R ℂ)  :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ u : Rˣ, (u : R) - 1 ∈ I ∧ χ u ≠ 1

theorem IsPrimitiveOnIdeals.inv {χ : MulChar R ℂ} (hχ : IsPrimitiveOnIdeals χ) :
    IsPrimitiveOnIdeals χ⁻¹ := by
  intro I hI
  obtain ⟨u, hu, hχu⟩ := hχ I hI
  refine ⟨u, hu, ?_⟩
  intro hinv
  apply hχu
  simpa only [← MulChar.star_apply', star_star, star_one] using congrArg star hinv

def transform (ψ : AddChar R ℂ) (f : R → ℂ) (a)  :=
  ∑ x : R, f x * ψ (a * x)

variable (χ : MulChar R ℂ) (hχ : IsPrimitiveOnIdeals χ) (ψ : AddChar R ℂ)
include hχ

theorem transform_primitive_character (a) :
    transform ψ χ a = χ⁻¹ a * gaussSum χ ψ := show gaussSum χ (ψ.mulShift a) = χ⁻¹ a * gaussSum χ ψ by
        by_cases ha : IsUnit a
        · simpa  using gaussSum_mulShift_eq χ ψ ha.unit
        · rw [show gaussSum χ (ψ.mulShift a) = 0 by
            obtain ⟨u, hu, hχu⟩ := show ∃ u : Rˣ, a * (u : R) = a ∧ χ (u : R) ≠ 1 by
                obtain ⟨b, hb, hab⟩ := show ∃ b : R, b ≠ 0 ∧ a * b = 0 by
                    by_contra! h
                    apply ha
                    apply IsLeftRegular.isUnit_of_finite
                    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
                    grind
                obtain ⟨u, hu, hχu⟩ := hχ _ (show Ideal.span ({b} : Set R) ≠ ⊥ by
                    intro hI
                    have hbI := Ideal.mem_span_singleton_self b
                    rw [hI] at hbI
                    exact hb hbI)
                obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hu
                grind
            have hshift : (ψ.mulShift a).mulShift u = ψ.mulShift a := by
              ext x
              simp only [AddChar.mulShift_apply, ← mul_assoc, hu]
            have heq := gaussSum_mulShift χ (ψ.mulShift a) u
            grind,
            MulChar.map_nonunit _ ha, zero_mul]

theorem primitive_gaussSum_norm_sq (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = Fintype.card R := by
  apply Complex.ofReal_inj.mp
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simpa only [starRingEnd_apply, mul_comm, Complex.ofReal_natCast] using
    by
        have hinv := show ∑ a : R, transform ψ χ a * ψ (-(a * 1)) = (Fintype.card R : ℂ) * (χ) 1 by
            classical
            simp only [transform, Finset.sum_mul]
            rw [Finset.sum_comm]
            calc
              _ =
                  ∑ y : R, (χ) y * ∑ a : R, ψ (a * (y - 1)) := by
                apply Finset.sum_congr rfl
                intro y _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro a _
                rw [mul_assoc, ← AddChar.map_add_eq_mul]
                congr 2
                ring
              _ = _ := by
                simp only [AddChar.sum_mulShift _ hψ, sub_eq_zero]
                simp [mul_ite, mul_comm]
        simp only [transform_primitive_character χ hχ, mul_one, map_one, mul_one] at hinv
        rw [star_gaussSum_eq]
        calc
          _ =
              _ := by
            change gaussSum χ ψ * ∑ a : R, χ⁻¹ a * ψ⁻¹ a = _
            rw [Finset.mul_sum]
            simp only [AddChar.inv_apply]
            ring
          _ = _ := hinv
