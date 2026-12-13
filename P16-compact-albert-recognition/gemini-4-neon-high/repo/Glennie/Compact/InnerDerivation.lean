module
public import Glennie.Native.CubicIdentity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Glennie.Compact
noncomputable section
set_option autoImplicit false

def innerDer (a b z : Albert) : Albert := jordan a (jordan b z) - jordan b (jordan a z)

def innerDerLinear (a b : Albert) : Albert →ₗ[ℝ] Albert :=
  (jordanLinear a).comp (jordanLinear b) - (jordanLinear b).comp (jordanLinear a)

@[simp] theorem innerDerLinear_apply (a b z : Albert) :
    innerDerLinear a b z = innerDer a b z := rfl

def IsJordanDerivation (D : Albert →ₗ[ℝ] Albert) : Prop :=
  ∀ x y, D (jordan x y) = jordan (D x) y + jordan x (D y)

def TraceFree (D : Albert →ₗ[ℝ] Albert) : Prop := ∀ x, trace (D x) = 0

theorem isJordanDerivation_innerDerLinear (a b : Albert) :
    IsJordanDerivation (innerDerLinear a b) := by
  let defect (x y : Albert) := jordan (jordan x y) (jordan x x) - jordan x (jordan y (jordan x x))
  let polar (x₁ x₂ x₃ y : Albert) :=
    (jordan (jordan x₁ y) (jordan x₂ x₃) - jordan x₁ (jordan y (jordan x₂ x₃))) +
    (jordan (jordan x₂ y) (jordan x₃ x₁) - jordan x₂ (jordan y (jordan x₃ x₁))) +
    (jordan (jordan x₃ y) (jordan x₁ x₂) - jordan x₃ (jordan y (jordan x₁ x₂)))
  have hdef (x y : Albert) : defect x y = 0 := by simp only [defect, jordan_identity, sub_self]
  have hpol (x₁ x₂ x₃ y : Albert) : polar x₁ x₂ x₃ y = 0 := by
    have h : polar x₁ x₂ x₃ y = (1 / 2 : ℝ) •
        (defect (x₁ + x₂ + x₃) y - defect (x₁ + x₂) y - defect (x₁ + x₃) y -
          defect (x₂ + x₃) y + defect x₁ y + defect x₂ y + defect x₃ y) := by
      simp only [polar, defect, jordan_add_left, jordan_add_right,
        jordan_comm x₂ x₁, jordan_comm x₃ x₁, jordan_comm x₃ x₂]; module
    rw [h]; simp [hdef]
  intro z x
  have E1 := hpol x a z b
  have E2 := hpol x b z a
  simp only [innerDerLinear_apply, innerDer, polar, jordan_sub_left, jordan_sub_right,
    jordan_comm x a, jordan_comm x b, jordan_comm z a, jordan_comm z b, jordan_comm b a,
    jordan_comm (jordan b z) (jordan a x), jordan_comm (jordan a z) (jordan b x),
    jordan_comm (jordan a (jordan b z)) x, jordan_comm (jordan b (jordan a z)) x] at E1 E2 ⊢
  linear_combination (norm := module) E2 - E1

theorem traceFree_innerDerLinear (a b : Albert) : TraceFree (innerDerLinear a b) := fun z => by
  have h1 := inner_jordan_associative a b z
  have h2 := inner_jordan_associative b a z
  simp only [inner] at h1 h2
  rw [innerDerLinear_apply, innerDer, trace_sub, ← h1, ← h2, jordan_comm b a, sub_self]

theorem IsJordanDerivation.zero : IsJordanDerivation 0 := fun _ _ => by simp

theorem IsJordanDerivation.add {D E : Albert →ₗ[ℝ] Albert} (hD : IsJordanDerivation D)
    (hE : IsJordanDerivation E) : IsJordanDerivation (D + E) := fun x y => by
  simp only [LinearMap.add_apply, hD x y, hE x y, jordan_add_left, jordan_add_right]; module

theorem IsJordanDerivation.smul (r : ℝ) {D : Albert →ₗ[ℝ] Albert}
    (hD : IsJordanDerivation D) : IsJordanDerivation (r • D) := fun x y => by
  simp only [LinearMap.smul_apply, hD x y, jordan_smul_left, jordan_smul_right, smul_add]

theorem IsJordanDerivation.sum {ι : Type*} (s : Finset ι) (D : ι → Albert →ₗ[ℝ] Albert)
    (hD : ∀ i ∈ s, IsJordanDerivation (D i)) : IsJordanDerivation (∑ i ∈ s, D i) :=
  Finset.sum_induction D IsJordanDerivation (fun _ _ h₁ h₂ => h₁.add h₂) .zero hD

theorem IsJordanDerivation.map_one {D : Albert →ₗ[ℝ] Albert} (hD : IsJordanDerivation D) :
    D 1 = 0 := by
  have h := hD 1 1; simp only [jordan_unit_left, jordan_unit_right] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

theorem TraceFree.zero : TraceFree 0 := fun _ => by simp [trace]

theorem TraceFree.add {D E : Albert →ₗ[ℝ] Albert} (hD : TraceFree D) (hE : TraceFree E) :
    TraceFree (D + E) := fun x => by simp [trace_add, hD x, hE x]

theorem TraceFree.smul (r : ℝ) {D : Albert →ₗ[ℝ] Albert} (hD : TraceFree D) :
    TraceFree (r • D) := fun x => by simp [trace_smul, hD x]

theorem TraceFree.sum {ι : Type*} (s : Finset ι) (D : ι → Albert →ₗ[ℝ] Albert)
    (hD : ∀ i ∈ s, TraceFree (D i)) : TraceFree (∑ i ∈ s, D i) :=
  Finset.sum_induction D TraceFree (fun _ _ h₁ h₂ => h₁.add h₂) .zero hD

end
end Glennie.Compact
