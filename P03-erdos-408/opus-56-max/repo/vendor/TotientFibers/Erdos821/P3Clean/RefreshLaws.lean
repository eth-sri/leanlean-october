module

public import Erdos821.P3Clean.Baseline

/-! Product laws with deterministic shared coordinates and fresh unshared coordinates. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

variable {I : Type*}

def productMass [Fintype I] {α : I → Type*} (mu : ∀ i, α i → ℝ)
    (a : ∀ i, α i)  := ∏ i, mu i (a i)

def refreshMatches {α : I → Type*} (shared : I → Prop) (a b : ∀ i, α i)  :=
  ∀ i, shared i → a i = b i

variable [Fintype I]

section
variable {α : I → Type*} (shared : I → Prop) (mu : ∀ i, α i → ℝ)

def refreshMass (b : ∀ i, α i)  :=
  ∏ i, if shared i then 1 else mu i (b i)

section
variable (a b : ∀ i, α i)

def refreshKernel  :=
  if refreshMatches shared a b then refreshMass shared mu b else 0

theorem refreshKernel_eq_prod :
    refreshKernel shared mu a b =
      ∏ i, if shared i then if a i = b i then 1 else 0 else mu i (b i) := by
  classical
  by_cases h : refreshMatches shared a b
  · simp only [refreshKernel, ite_eq_left h, refreshMass]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : shared i
    · simp only [ite_eq_left hi, ite_eq_left (h i hi)]
    grind
  · rw [refreshKernel, ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    grind

end

end

theorem refreshKernel_row_sum [DecidableEq I] {α : I → Type*} [∀ i, Fintype (α i)]
    (shared) (mu : ∀ i, α i → ℝ) (hmu : ∀ i, ∑ x, mu i x = 1)
    (a : ∀ i, α i) : ∑ b, refreshKernel shared mu a b = 1 := by
  classical
  simp only [refreshKernel_eq_prod]
  rw [← Fintype.prod_sum (fun i x => if shared i then if a i = x then 1 else 0 else mu i x)]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : shared i
  · simp [hi]
  · simp only [ite_eq_right hi, hmu i]

theorem refreshMass_reversal {α : I → Type*}
    (shared) (mu : ∀ i, α i → ℝ) (a b : ∀ i, α i)
    (h : refreshMatches shared a b) :
    productMass mu a * refreshMass shared mu b = productMass mu b * refreshMass shared mu a := by
  simp only [productMass, refreshMass, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : shared i
  · simp only [ite_eq_left hi, h i hi]
  grind
