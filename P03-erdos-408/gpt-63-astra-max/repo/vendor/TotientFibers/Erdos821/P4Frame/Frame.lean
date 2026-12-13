module

public import OAI.NumberTheory.PrimeGaps.MultiplicativeSieve

@[expose] public section

namespace Erdos821.P4Frame
open scoped Classical ComplexConjugate

noncomputable section

def frameCellMass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j : κ) : ℝ :=
  ∑ x, if cell x = j then w x else 0

section
variable {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ] (w : α → ℝ) (cell : α → κ)
  (χ : γ → α → ℂ) (ξ : ℝ)

def frameCellKernel (D X : α) : ℂ :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell <| cell X : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0

def frameCellApply (f : α → ℂ) (X : α) : ℂ :=
  ∑ D, (w D : ℂ) * frameCellKernel w cell χ ξ D X * f D

end

def weightedFrameNorm {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℂ) : ℝ :=
  Real.sqrt <| ∑ x, w x * ‖f x‖ ^ 2

/-- §3 conditional frame estimate. Weights need not have total mass one.
There is no cell-count cost: distinct cells are orthogonal blocks.
Suggested route: weighted vectors sqrt(w x) χ(c,x) / sqrt(cell mass),
then OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram and gram_large_sieve
(OAI.NumberTheory.PrimeGaps.AdditiveSieve, prebuilt). -/
def CellFrameTask : Prop :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f

end

noncomputable section
variable {α κ γ : Type*} [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]

section
variable (w : α → ℝ)

section
variable (cell : α → κ)

/-- Cell coefficient: weighted inner product of `χ c` with `f` over cell `j`. -/
def cellCoeff (χ : γ → α → ℂ) (f : α → ℂ)
    (j : κ) (c : γ) : ℂ :=
  ∑ D, if cell D = j then (w D : ℂ) * star (χ c D) * f D else 0

omit [Fintype κ] in
lemma mass_nonneg (hw : ∀ x, 0 ≤ w x) (j : κ) :
    0 ≤ frameCellMass w cell j := by
  unfold frameCellMass
  apply Finset.sum_nonneg
  grind

section
variable (χ : γ → α → ℂ)

section
variable (ξ : ℝ) (f : α → ℂ) (X : α)

omit [Fintype κ] in
/-- `Tf` vanishes on cells whose mass is below `ξ`. -/
lemma apply_eq_zero_of_lt (h : ¬ ξ ≤ frameCellMass w cell (cell X)) :
    frameCellApply w cell χ ξ f X = 0 := by
  unfold frameCellApply frameCellKernel
  apply Finset.sum_eq_zero
  intro D _
  grind

omit [Fintype κ] in
/-- `Tf` formula on cells whose mass reaches `ξ`. -/
lemma apply_eq_formula_of_le (h : ξ ≤ frameCellMass w cell (cell X)) :
    frameCellApply w cell χ ξ f X =
      (frameCellMass w cell <| cell X : ℂ)⁻¹ *
        ∑ c, cellCoeff w cell χ f (cell X) c * χ c X := by
  classical
  unfold frameCellApply frameCellKernel cellCoeff
  have hker : ∀ D : α,
      (if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
        (frameCellMass w cell <| cell X : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
        else 0)
      = if cell D = cell X then
        (frameCellMass w cell <| cell X : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
        else 0 := by
    intro D
    by_cases hD : cell D = cell X
    · simp [hD, h]
    · simp [hD]
  simp_rw [hker]
  have hexpand : ∀ D : α,
      (w D : ℂ) *
        (if cell D = cell X then
          (frameCellMass w cell <| cell X : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
          else 0) * f D
      = (frameCellMass w cell <| cell X : ℂ)⁻¹ *
        ∑ c, (if cell D = cell X then (w D : ℂ) * star (χ c D) * f D else 0) *
          χ c X := by
    intro D
    by_cases hD : cell D = cell X
    · simp only [hD, ite_true]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    · simp [hD]
  simp_rw [hexpand]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]

end

/-- Weighted cell vector `√w(x) χ(c,x)` supported on cell `j`. -/
def cellVec (j : κ) (c : γ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun x => if cell x = j then ((Real.sqrt <| w x : ℝ) : ℂ) * χ c x else 0

end

/-- Weighted signal vector `√w(x) f(x)` supported on cell `j`. -/
def cellU (f : α → ℂ) (j : κ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun x => if cell x = j then ((Real.sqrt <| w x : ℝ) : ℂ) * f x else 0

end

omit [Fintype α] in
lemma sqrt_mul_self_complex (hw : ∀ x, 0 ≤ w x) (x : α) :
    ((Real.sqrt <| w x : ℝ) : ℂ) * ((Real.sqrt <| w x : ℝ) : ℂ) = (w x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt <| hw x]

end

omit [Fintype α] in
lemma star_sqrt_complex (x : α) (w : α → ℝ) :
    star ((Real.sqrt <| w x : ℝ) : ℂ) = ((Real.sqrt <| w x : ℝ) : ℂ) := by
  simp

section
variable (w : α → ℝ) (cell : α → κ)

section
variable (χ : γ → α → ℂ) (f : α → ℂ) (hw : ∀ x, 0 ≤ w x) (j : κ)
include hw

omit [Fintype κ] [Fintype γ] in
lemma inner_cellVec (c d : γ) :
    inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d) =
      ∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0 := by
  classical
  unfold cellVec
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [hx, ite_true]
    rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hconj : conj (((Real.sqrt <| w x : ℝ) : ℂ) * χ c x) =
        ((Real.sqrt <| w x : ℝ) : ℂ) * star (χ c x) := by
      rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    grind
  · simp [hx]

omit [Fintype κ] [Fintype γ] in
lemma inner_cellU (c : γ) :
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
    have hconj : conj (((Real.sqrt <| w x : ℝ) : ℂ) * χ c x) =
        ((Real.sqrt <| w x : ℝ) : ℂ) * star (χ c x) := by
      rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    grind
  · simp [hx]

end

omit [Fintype κ] in
lemma norm_cellU_sq (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) :
    ‖cellU w cell f j‖ ^ 2 =
      ∑ x, if cell x = j then w x * ‖f x‖ ^ 2 else 0 := by
  classical
  have h : ‖cellU w cell f j‖ ^ 2 = ∑ x, ‖cellU w cell f j x‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [cellU, hx, ite_true, PiLp.toLp_apply]
    have hnorm_sqrt : ‖((Real.sqrt <| w x : ℝ) : ℂ)‖ = Real.sqrt (w x) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| Real.sqrt_nonneg _]
    rw [norm_mul, hnorm_sqrt, mul_pow, Real.sq_sqrt <| hw x]
  · simp [cellU, hx, PiLp.toLp_apply]

variable (χ : γ → α → ℂ)

section
variable (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) (j : κ)
  (hoff : ∀ c d : γ, c ≠ d →
    ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
  (c : γ)
include hw hχ

omit [Fintype κ] [Fintype γ] in
lemma inner_diag_le :
    ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j c‖ ≤
      frameCellMass w cell j := by
  classical
  rw [inner_cellVec w cell χ hw j c c]
  calc _ ≤ ∑ x, (if cell x = j then w x else 0) :=
      le_trans (norm_sum_le _ _) (by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : cell x = j
        · simp only [hx, ite_true]
          have h1 : ‖((w x : ℝ) : ℂ)‖ = w x := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| hw x]
          have hstar_norm : ‖star <| χ c x‖ = ‖χ c x‖ := by simp
          have hχ1 := hχ c x
          have hprod : ‖χ c x‖ * ‖χ c x‖ ≤ 1 := le_of_le_of_eq (mul_le_mul hχ1 hχ1 (norm_nonneg _) zero_le_one) <| one_mul 1
          calc _
              = ‖((w x : ℝ) : ℂ)‖ * ‖star <| χ c x‖ * ‖χ c x‖ := by
                simp
            _ = w x * (‖χ c x‖ * ‖χ c x‖) := by grind
            _ ≤ w x := le_of_le_of_eq (by
                apply mul_le_mul_of_nonneg_left hprod <| hw x) <| mul_one _
        · simp [hx])
    _ = _ := rfl

include hδ hoff in
omit [Fintype κ] in
lemma row_sum_le :
    ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖ ≤
      frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
  classical
  have hdiag :=
    inner_diag_le w cell χ hw hχ j c
  have hoff' : ∀ d ∈ Finset.univ.erase c,
      ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖ ≤ δ := by
    intro d hd
    have hne : c ≠ d := by
      intro heq
      exact Finset.mem_erase.mp hd |>.1 heq.symm
    have hne' : c ≠ d := hne
    -- inner equals hypothesis sum
    rw [inner_cellVec w cell χ hw j c d]
    exact hoff c d hne'
  have hsplit : ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖ =
      ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j c‖ +
        ∑ d ∈ Finset.univ.erase c,
          ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖ := by
    linarith [(Finset.add_sum_erase (Finset.univ : Finset γ)
      (fun d => ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖)
      <| Finset.mem_univ c)]
  rw [hsplit]
  have herase_le : ∑ d ∈ Finset.univ.erase c,
        ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖ ≤
      (Finset.univ.erase c |>.card : ℝ) * δ := le_of_le_of_eq (Finset.sum_le_sum hoff') <| by
          simp
  have hcard_le : (Finset.univ.erase c |>.card : ℝ) ≤ (Fintype.card γ : ℝ) := by
    have hle : (Finset.univ.erase c).card ≤ (Finset.univ : Finset γ).card :=
      Finset.card_le_card <| Finset.erase_subset _ _
    rw [Finset.card_univ] at hle
    exact_mod_cast hle
  nlinarith

end

variable (f : α → ℂ)

/-- Synthesis vector `∑ c, a_c • v_c` for cell `j`. -/
def synthVec (j : κ) : EuclideanSpace ℂ α :=
  ∑ c ∈ (Finset.univ : Finset γ),
    cellCoeff w cell χ f j c • cellVec w cell χ j c

section
variable (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) (j : κ)
  (hoff : ∀ c d : γ, c ≠ d →
    ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
include hw hχ hδ hoff

omit [Fintype κ] in
lemma norm_synth_le :
    ‖synthVec w cell χ f j‖ ^ 2 ≤
      (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
        ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 := by
  classical
  have hrows : ∀ c ∈ (Finset.univ : Finset γ),
      ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) <| cellVec w cell χ j d‖ ≤
        frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := fun c _ => row_sum_le w cell χ hw hχ δ hδ j hoff c
  have hgram := OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram
    (Finset.univ : Finset γ) (cellVec w cell χ j)
    <| cellCoeff w cell χ f j
  have hdef : (∑ i ∈ (Finset.univ : Finset γ),
      cellCoeff w cell χ f j i • cellVec w cell χ j i) =
      synthVec w cell χ f j := rfl
  rw [hdef] at hgram
  -- hgram : ‖synth‖^2 ≤ ∑_c ‖a_c‖^2 * row_c
  calc _ ≤ ∑ c ∈ (Finset.univ : Finset γ),
          ‖cellCoeff w cell χ f j c‖ ^ 2 *
            (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) :=
      le_trans hgram <| by
        bound
    _ = _ := by
        rw [← Finset.sum_mul, mul_comm]

omit [Fintype κ] in
lemma coeff_energy_le :
    ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 ≤
      (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
        ‖cellU w cell f j‖ ^ 2 := by
  classical
  have hB : 0 ≤ frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    have hM := mass_nonneg w cell hw j
    have hcard : 0 ≤ (Fintype.card γ : ℝ) * δ := by
      apply mul_nonneg
      · exact_mod_cast Nat.zero_le _
      · exact hδ
    linarith
  have hlarge := OAI.LargePrimeGaps.gram_large_sieve
    (Finset.univ : Finset γ) (cellVec w cell χ j) hB (by
      intro c _
      exact row_sum_le w cell χ hw hχ δ hδ j hoff c) <| cellU w cell f j
  -- hlarge : ∑_c ‖inner (v c) u‖^2 ≤ B * ‖u‖^2
  simp_rw [show ∀ c : γ, ‖inner ℂ (cellVec w cell χ j c) <| cellU w cell f j‖ ^ 2 =
      ‖cellCoeff w cell χ f j c‖ ^ 2 by
    intro c
    rw [inner_cellU w cell χ f hw j c]] at hlarge
  exact hlarge

end

omit [Fintype κ] in
lemma synth_apply (j : κ) (X : α) :
    synthVec w cell χ f j X =
      if cell X = j then ((Real.sqrt <| w X : ℝ) : ℂ) *
        (∑ c, cellCoeff w cell χ f j c * χ c X) else 0 := by
  classical
  unfold synthVec cellVec
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : cell X = j
  · simp only [hx, ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp [hx]

variable (hw : ∀ x, 0 ≤ w x)
include hw

omit [Fintype κ] in
lemma norm_synth_sq (j : κ) :
    ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 := by
  classical
  have h : ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, ‖synthVec w cell χ f j X‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [h]
  apply Finset.sum_congr rfl
  intro X _
  rw [synth_apply w cell χ f j X]
  by_cases hx : cell X = j
  · simp only [hx, ite_true]
    have hnorm_sqrt : ‖((Real.sqrt <| w X : ℝ) : ℂ)‖ = Real.sqrt (w X) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| Real.sqrt_nonneg _]
    rw [norm_mul, hnorm_sqrt, mul_pow, Real.sq_sqrt <| hw X]
  · simp [hx]

omit [Fintype κ] in
lemma per_cell_le (hχ : ∀ c x, ‖χ c x‖ ≤ 1)
    (ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hoff : ∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
    (j : κ) (hMj : ξ ≤ frameCellMass w cell j) :
    (∑ X, if cell X = j then
      w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0) ≤
      (1 + (Fintype.card γ : ℝ) * δ / ξ) ^ 2 *
        (∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0) := by
  classical
  set M := frameCellMass w cell j with hMdef
  set B : ℝ := M + (Fintype.card γ : ℝ) * δ with hBdef
  set C : ℝ := 1 + (Fintype.card γ : ℝ) * δ / ξ with hCdef
  have hMpos := lt_of_lt_of_le hξ hMj
  have hMnonneg := le_of_lt hMpos
  have hcard_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := by
    apply mul_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hδ
  have hBnonneg : 0 ≤ B := by simp [hBdef]; linarith
  have hoff_j :=
    hoff j hMj
  have hsynth : ‖synthVec w cell χ f j‖ ^ 2 ≤ B ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
    have h1 := norm_synth_le w cell χ f hw hχ δ hδ j hoff_j
    have h2 := coeff_energy_le w cell χ f hw hχ δ hδ j hoff_j
    have hu2 := norm_cellU_sq w cell f hw j
    rw [← hBdef] at h1 h2
    -- h1 : ‖synth‖^2 ≤ B * ∑‖a‖^2, h2 : ∑‖a‖^2 ≤ B * ‖u‖^2
    exact le_trans h1 <| le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 hBnonneg) <| by ring
  have hu_eq :=
    norm_cellU_sq w cell f hw j
  have hsynth_eq :=
    norm_synth_sq w cell χ f hw j
  -- Relate Tf energy to synth energy via M⁻²
  have hE_eq : (∑ X, if cell X = j then
      w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0) =
      (M ^ 2)⁻¹ * (∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    by_cases hx : cell X = j
    · simp only [hx, ite_true]
      have hMX : frameCellMass w cell (cell X) = M := by
        simp [hMdef, hx]
      have hTf := apply_eq_formula_of_le w cell χ ξ f X <| by
        rw [hMX]; exact hMj
      have hcoeff : ∀ c : γ, cellCoeff w cell χ f (cell X) c =
          cellCoeff w cell χ f j c := by
        intro c
        simp [hx]
      rw [hTf]
      simp_rw [hcoeff]
      rw [hMX]
      -- ‖M⁻¹ * S‖^2 = M⁻² * ‖S‖^2
      have hS : ∀ S : ℂ, w X * ‖((M : ℝ) : ℂ)⁻¹ * S‖ ^ 2 =
          (M ^ 2)⁻¹ * (w X * ‖S‖ ^ 2) := by
        intro S
        rw [norm_mul, show ‖((M : ℝ) : ℂ)⁻¹‖ = M⁻¹ by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos], mul_pow, inv_pow]
        ring
      exact hS _
    · simp [hx]
  rw [hE_eq, ← hsynth_eq, ← hu_eq]
  -- Now goal: M⁻² * ‖synth‖^2 ≤ C^2 * E_j, with ‖synth‖^2 ≤ B^2 * E_j
  have hBM_le : B / M ≤ C := by
    simp only [hBdef, hCdef]
    have ha_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := hcard_nonneg
    have h1div : (1 : ℝ) / M ≤ 1 / ξ :=
      one_div_le_one_div_of_le hξ hMj
    have hdiv : (Fintype.card γ : ℝ) * δ / M ≤
        (Fintype.card γ : ℝ) * δ / ξ := by
      gcongr
    rw [show (M + (Fintype.card γ : ℝ) * δ) / M =
        1 + (Fintype.card γ : ℝ) * δ / M by
      field_simp]
    linarith [hdiv]
  have hBM_nonneg := div_nonneg hBnonneg <| le_of_lt hMpos
  have hmain : (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2 ≤
      C ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
    have h1 : (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2 ≤
        (M ^ 2)⁻¹ * (B ^ 2 * ‖cellU w cell f j‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left hsynth <| by positivity
    rw [show (M ^ 2)⁻¹ * (B ^ 2 * ‖cellU w cell f j‖ ^ 2) =
        (B / M) ^ 2 * ‖cellU w cell f j‖ ^ 2 by
      rw [div_pow]
      field_simp] at h1
    exact le_trans h1 <| by
          apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBM_nonneg hBM_le 2) <| sq_nonneg _
  exact hmain

end

theorem CellFrameTask_proof : CellFrameTask := by
  classical
  intro α κ γ _ _ _ _ w cell χ ξ δ hw hχ hξ hδ hoff f
  unfold weightedFrameNorm
  set C : ℝ := 1 + (Fintype.card γ : ℝ) * δ / ξ with hCdef
  have hcard_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := by
    apply mul_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hδ
  have hCdiv_nonneg :=
    div_nonneg hcard_nonneg <| le_of_lt hξ
  have hC_nonneg : 0 ≤ C := by simp [hCdef]; linarith
  have hC_sq_nonneg : 0 ≤ C ^ 2 := sq_nonneg _
  -- Partition of total energies over cells
  have hpart : ∀ g : α → ℝ,
      (∑ j : κ, ∑ X : α, (if cell X = j then g X else 0)) = ∑ X, g X := by
    intro g
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    have hsingle : (∑ j : κ, (if cell X = j then g X else 0)) = g X := Eq.trans
        rfl
        <| Eq.trans
          (Finset.sum_eq_single (cell X)
              (fun b _ hb => by
                grind)
              <| absurd <| Finset.mem_univ _)
          <| ite_eq_left rfl
    exact hsingle
  -- Actually `∑ j : κ, ...` is `∑ j ∈ univ, ...` definitionally; adjust
  have hE_part : (∑ j : κ, ∑ X : α, (if cell X = j then w X * ‖f X‖ ^ 2 else 0))
      = ∑ X, w X * ‖f X‖ ^ 2 := hpart _
  have hE'_part : (∑ j : κ, ∑ X : α,
      (if cell X = j then w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0))
      = ∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 := hpart _
  -- Per-cell bound
  have hcell : ∀ j : κ,
      (∑ X : α, (if cell X = j then
        w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0)) ≤
        C ^ 2 * (∑ X : α, (if cell X = j then w X * ‖f X‖ ^ 2 else 0)) := by
    intro j
    by_cases hMj : ξ ≤ frameCellMass w cell j
    · have hle := per_cell_le w cell χ f hw hχ ξ δ hξ hδ hoff j hMj
      exact hle
    · -- Vanishing block
      have hzero : (∑ X : α, (if cell X = j then
          w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro X _
        by_cases hx : cell X = j
        · simp only [hx, ite_true]
          have hMX : frameCellMass w cell (cell X) = frameCellMass w cell j := by
            simp [hx]
          have hTf0 := apply_eq_zero_of_lt w cell χ ξ f X <| by
            rw [hMX]; exact hMj
          simp [hTf0]
        · simp [hx]
      rw [hzero]
      apply mul_nonneg <| sq_nonneg _
      apply Finset.sum_nonneg
      intro X _
      by_cases hx : cell X = j
      · bound
      · simp [hx]
  -- Take square roots
  have hsqrt : Real.sqrt (∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2) ≤
      C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) := by
    have hE_nonneg : 0 ≤ ∑ X, w X * ‖f X‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro X _
      apply mul_nonneg (hw X) <| sq_nonneg _
    rw [show C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) =
        Real.sqrt (C ^ 2 * (∑ X, w X * ‖f X‖ ^ 2)) by
      rw [Real.sqrt_mul hC_sq_nonneg, Real.sqrt_sq hC_nonneg]]
    exact Real.sqrt_le_sqrt <| by
      rw [← hE'_part, ← hE_part, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact hcell j
  exact hsqrt

end

end Erdos821.P4Frame
