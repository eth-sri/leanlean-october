module

public import OAI.NumberTheory.PrimeGaps.AdditiveSieve

@[expose] public section

open scoped Classical ComplexConjugate

namespace Erdos821.P4Frame

noncomputable section

def frameCellMass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j)  :=
  ∑ x, if cell x = j then w x else 0

section
variable {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ] (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ)

def frameCellKernel (D X)  :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0

def frameCellApply
    (f : α → ℂ) (X)  :=
  ∑ D, w D * frameCellKernel w cell χ ξ D X * f D

end

def weightedFrameNorm {α } [Fintype α] (w : α → ℝ) (f : α → ℂ)  :=
  Real.sqrt (∑ x, w x * ‖f x‖ ^ 2)

/-- §3 conditional frame estimate. Weights need not have total mass one.
There is no cell-count cost: distinct cells are orthogonal blocks.
Suggested route: weighted vectors sqrt(w x) χ(c,x) / sqrt(cell mass),
then OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram and gram_large_sieve
(OAI.NumberTheory.PrimeGaps.AdditiveSieve, prebuilt). -/
def CellFrameTask  :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then w x * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + Fintype.card γ * δ / ξ) * weightedFrameNorm w f

end

noncomputable section

variable {α κ γ : Type*} [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]

variable (w : α → ℝ)

section
variable (cell : α → κ)

section
variable (χ : γ → α → ℂ)

/-- Cell coefficient: weighted inner product of `χ c` with `f` over cell `j`. -/
def cellCoeff (f : α → ℂ)
    (j) (c)  :=
  ∑ D, if cell D = j then w D * star (χ c D) * f D else 0

/-- Weighted cell vector `√w(x) χ(c,x)` supported on cell `j`. -/
def cellVec (j : κ) (c : γ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun x => if cell x = j then Real.sqrt (w x) * χ c x else 0)

end

/-- Weighted signal vector `√w(x) f(x)` supported on cell `j`. -/
def cellU (f : α → ℂ) (j : κ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun x => if cell x = j then Real.sqrt (w x) * f x else 0)

end

omit [Fintype α] in
lemma sqrt_mul_self_complex (hw : ∀ x, 0 ≤ w x) (x) :
    Real.sqrt (w x) * Real.sqrt (w x) = (w x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw x)]

variable (cell : α → κ) (χ : γ → α → ℂ)

omit [Fintype κ] [Fintype γ] in
lemma inner_cellVec
    (hw : ∀ x, 0 ≤ w x) (j) (c d) :
    inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d) =
      ∑ x, if cell x = j then w x * star (χ c x) * χ d x else 0 := by
  classical
  unfold cellVec
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hconj : conj (Real.sqrt (w x) * χ c x) =
        Real.sqrt (w x) * star (χ c x) := by
      simp
    grind
  · simp [hx]

omit [Fintype κ] [Fintype γ] in
lemma inner_cellU (f)
    (hw : ∀ x, 0 ≤ w x) (j) (c) :
    inner ℂ (cellVec w cell χ j c) (cellU w cell f j) = cellCoeff w cell χ f j c := by
  classical
  unfold cellVec cellU cellCoeff
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [hx, ite_true]
    rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hconj : conj (Real.sqrt (w x) * χ c x) =
        Real.sqrt (w x) * star (χ c x) := by
      simp
    grind
  · rw [ite_eq_right hx]
    simp only
    simp [hx]

omit [Fintype κ] in
lemma row_sum_le
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ) (hδ : 0 ≤ δ)
    (j)
    (hoff : ∀ c d, c ≠ d →
      ‖∑ x, if cell x = j then w x * star (χ c x) * χ d x else 0‖ ≤ δ)
    (c) :
    ∑ d ∈ Finset.univ,
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
      frameCellMass w cell j + Fintype.card γ * δ := by
  classical
  have hdiag : ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ ≤
      frameCellMass w cell j :=
    by
        classical
        rw [inner_cellVec w cell χ hw j c c]
        calc _
            ≤ _ :=
              norm_sum_le _ _
          _ ≤ _ := by
              apply Finset.sum_le_sum
              intro x _
              by_cases hx : cell x = j
              · simp only [hx, ite_true]
                have h1 : ‖(w x : ℂ)‖ = w x := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x)]
                have hstar_norm : ‖star (χ c x)‖ = ‖χ c x‖ := by simp
                have hχ1 : ‖χ c x‖ ≤ 1 := hχ c x
                have hnn : 0 ≤ ‖χ c x‖ := norm_nonneg _
                calc _
                    = ‖(w x : ℂ)‖ * ‖star (χ c x)‖ * ‖χ c x‖ := by
                      simp
                  _ = w x * (‖χ c x‖ * ‖χ c x‖) := by grind
                  _ ≤ _ := by
                      apply mul_le_mul_of_nonneg_left (by nlinarith) (hw x)
                  _ = _ := mul_one _
              · simp [hx]
          _ = _ := rfl
  rw [show ∑ d ∈ Finset.univ, ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ = ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ + ∑ d ∈ Finset.univ.erase c, ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ by simp]
  have herase_le : ∑ d ∈ Finset.univ.erase c,
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
      (Finset.univ.erase c).card * δ := by
    calc _
        ≤ _ :=
          Finset.sum_le_sum (show ∀ d ∈ Finset.univ.erase c, ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤ δ by
              intro d hd
              rw [inner_cellVec w cell χ hw j c d]
              exact hoff c d (by grind))
      _ = _ := by
          simp
  have hcard_le : (Finset.univ.erase c).card ≤ (Fintype.card γ : ℝ) := by
    simp
  nlinarith

/-- Synthesis vector `∑ c, a_c • v_c` for cell `j`. -/
def synthVec (f)
    (j)  :=
  ∑ c ∈ Finset.univ,
    cellCoeff w cell χ f j c • cellVec w cell χ j c
