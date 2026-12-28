module

public import Erdos821.P4Frame.Frame
public import Erdos821.S34.FrameTasks
public import Erdos821.S34.CellSup
public import Erdos821.S34.OwnedLeafProofs

@[expose] public noncomputable section

namespace Erdos821.S34Core

open Blueprint.Analytic

theorem cellFrameTask_proof : CellFrameTask :=
  show Erdos821.P4Frame.CellFrameTask by
      classical
      intro α κ γ _ _ _ _ w cell χ ξ δ hw hχ hξ hδ hoff f
      unfold Erdos821.P4Frame.weightedFrameNorm
      set C : ℝ := 1 + Fintype.card γ * δ / ξ with hCdef
      have hpart : ∀ g : α → ℝ,
          ∑ j : κ, ∑ X : α, (if cell X = j then g X else 0) = ∑ X, g X := by
        intro g
        rw [Finset.sum_comm]
        simp
      -- Actually `∑ j : κ, ...` is `∑ j ∈ univ, ...` definitionally; adjust
      have hsqrt : Real.sqrt (∑ X, w X * ‖Erdos821.P4Frame.frameCellApply w cell χ ξ f X‖ ^ 2) ≤
          C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) := by
        rw [show C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) = Real.sqrt (C ^ 2 * ∑ X, w X * ‖f X‖ ^ 2) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by
            rw [← hpart _, ← hpart _, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j _
            exact (show ∀ j : κ, ∑ X : α, (if cell X = j then w X * ‖Erdos821.P4Frame.frameCellApply w cell χ ξ f X‖ ^ 2 else 0) ≤ C ^ 2 * ∑ X : α, if cell X = j then w X * ‖f X‖ ^ 2 else 0 by
                intro j
                by_cases hMj : ξ ≤ Erdos821.P4Frame.frameCellMass w cell j
                · have hle := show (∑ X, if cell X = j then w X * ‖Erdos821.P4Frame.frameCellApply w cell χ ξ f X‖ ^ 2 else 0) ≤ (1 + (Fintype.card γ : ℝ) * δ / ξ) ^ 2 * ∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0 by
                    classical
                    set M := Erdos821.P4Frame.frameCellMass w cell j with hMdef
                    set B : ℝ := M + Fintype.card γ * δ with hBdef
                    set C : ℝ := 1 + Fintype.card γ * δ / ξ with hCdef
                    have hMpos := lt_of_lt_of_le hξ hMj
                    have hcard_nonneg : 0 ≤ Fintype.card γ * δ := by
                      positivity
                    have hoff_j := hoff j hMj
                    have hsynth : ‖Erdos821.P4Frame.synthVec w cell χ f j‖ ^ 2 ≤ B ^ 2 * ‖Erdos821.P4Frame.cellU w cell f j‖ ^ 2 := by
                      have h1 := by
                          classical
                          have hgram := OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram
                            Finset.univ (Erdos821.P4Frame.cellVec w cell χ j)
                            (Erdos821.P4Frame.cellCoeff w cell χ f j)
                          rw [show ∑ i ∈ Finset.univ, Erdos821.P4Frame.cellCoeff w cell χ f j i • Erdos821.P4Frame.cellVec w cell χ j i = Erdos821.P4Frame.synthVec w cell χ f j from rfl] at hgram
                          -- hgram : ‖synth‖^2 ≤ ∑_c ‖a_c‖^2 * row_c
                          calc _
                              ≤ _ := hgram
                            _ ≤ _ := by
                                apply Finset.sum_le_sum
                                intro c hc
                                apply mul_le_mul_of_nonneg_left ((show ∀ c ∈ Finset.univ, ∑ d ∈ Finset.univ, ‖inner ℂ (Erdos821.P4Frame.cellVec w cell χ j c) (Erdos821.P4Frame.cellVec w cell χ j d)‖ ≤ Erdos821.P4Frame.frameCellMass w cell j + Fintype.card γ * δ by
                                    intro c _
                                    exact Erdos821.P4Frame.row_sum_le w cell χ hw hχ δ hδ j hoff_j c) c hc) (sq_nonneg _)
                            _ = _ := by
                                rw [← Finset.sum_mul, mul_comm]
                      have h2 := show ∑ c ∈ (Finset.univ : Finset γ), ‖Erdos821.P4Frame.cellCoeff w cell χ f j c‖ ^ 2 ≤ (Erdos821.P4Frame.frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) * ‖Erdos821.P4Frame.cellU w cell f j‖ ^ 2 by
                          classical
                          have hlarge := OAI.LargePrimeGaps.gram_large_sieve
                            Finset.univ (Erdos821.P4Frame.cellVec w cell χ j) (by
                                have hM := show 0 ≤ Erdos821.P4Frame.frameCellMass w cell j by
                                    unfold Erdos821.P4Frame.frameCellMass
                                    apply Finset.sum_nonneg
                                    grind
                                positivity) (show ∀ c ∈ (Finset.univ : Finset γ), ∑ d ∈ (Finset.univ : Finset γ), ‖inner ℂ (Erdos821.P4Frame.cellVec w cell χ j c) (Erdos821.P4Frame.cellVec w cell χ j d)‖ ≤ Erdos821.P4Frame.frameCellMass w cell j + (Fintype.card γ : ℝ) * δ by
                                intro c _
                                exact Erdos821.P4Frame.row_sum_le w cell χ hw hχ δ hδ j hoff_j c) (Erdos821.P4Frame.cellU w cell f j)
                          -- hlarge : ∑_c ‖inner (v c) u‖^2 ≤ B * ‖u‖^2
                          grind [Erdos821.P4Frame.inner_cellU]
                      rw [← hBdef] at h1 h2
                      -- h1 : ‖synth‖^2 ≤ B * ∑‖a‖^2, h2 : ∑‖a‖^2 ≤ B * ‖u‖^2
                      calc _
                          ≤ _ := h1
                        _ ≤ _ :=
                            mul_le_mul_of_nonneg_left h2 (by positivity)
                        _ = _ := by ring
                    rw [show (∑ X, if cell X = j then w X * ‖Erdos821.P4Frame.frameCellApply w cell χ ξ f X‖ ^ 2 else 0) = (M ^ 2)⁻¹ * ∑ X, if cell X = j then w X * ‖∑ c, Erdos821.P4Frame.cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro X _
                        by_cases hx : cell X = j
                        · simp only [hx, ite_true]
                          have hMX : Erdos821.P4Frame.frameCellMass w cell (cell X) = M := by
                            grind
                          have hle : ξ ≤ Erdos821.P4Frame.frameCellMass w cell (cell X) := by
                            linarith
                          rw [show Erdos821.P4Frame.frameCellApply w cell χ ξ f X = (Erdos821.P4Frame.frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, Erdos821.P4Frame.cellCoeff w cell χ f (cell X) c * χ c X by
                              classical
                              unfold Erdos821.P4Frame.frameCellApply Erdos821.P4Frame.frameCellKernel Erdos821.P4Frame.cellCoeff
                              simp_rw [show ∀ D : α, (if cell D = cell X ∧ ξ ≤ Erdos821.P4Frame.frameCellMass w cell (cell X) then (Erdos821.P4Frame.frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X else 0) = if cell D = cell X then (Erdos821.P4Frame.frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X else 0 by grind]
                              simp_rw [show ∀ D : α, (w D : ℂ) * (if cell D = cell X then (Erdos821.P4Frame.frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X else 0) * f D = (Erdos821.P4Frame.frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, (if cell D = cell X then (w D : ℂ) * star (χ c D) * f D else 0) * χ c X by
                                  intro D
                                  by_cases hD : cell D = cell X
                                  · simp only [hD, ite_true]
                                    simp_rw [Finset.mul_sum, Finset.sum_mul]
                                    grind
                                  · simp [hD]]
                              rw [← Finset.mul_sum]
                              congr 1
                              rw [Finset.sum_comm]
                              apply Finset.sum_congr rfl
                              intro c _
                              rw [Finset.sum_mul]]
                          simp_rw [show ∀ c : γ, Erdos821.P4Frame.cellCoeff w cell χ f (cell X) c = Erdos821.P4Frame.cellCoeff w cell χ f j c by grind]
                          rw [hMX]
                          -- ‖M⁻¹ * S‖^2 = M⁻² * ‖S‖^2
                          exact (show ∀ S : ℂ, w X * ‖(M : ℂ)⁻¹ * S‖ ^ 2 = (M ^ 2)⁻¹ * (w X * ‖S‖ ^ 2) by
                              intro S
                              rw [norm_mul, show ‖(M : ℂ)⁻¹‖ = M⁻¹ by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos], mul_pow, inv_pow]
                              ring) _
                        grind, ← show ‖Erdos821.P4Frame.synthVec w cell χ f j‖ ^ 2 = ∑ X, if cell X = j then w X * ‖∑ c, Erdos821.P4Frame.cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 by
                            classical
                            rw [EuclideanSpace.norm_sq_eq _]
                            apply Finset.sum_congr rfl
                            intro X _
                            rw [show (Erdos821.P4Frame.synthVec w cell χ f j) X = if cell X = j then ((Real.sqrt (w X) : ℝ) : ℂ) * ∑ c, Erdos821.P4Frame.cellCoeff w cell χ f j c * χ c X else 0 by
                                classical
                                unfold Erdos821.P4Frame.synthVec Erdos821.P4Frame.cellVec
                                simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                                by_cases hx : cell X = j
                                · simp only [hx, ite_true]
                                  rw [Finset.mul_sum]
                                  grind
                                · simp [hx]]
                            by_cases hx : cell X = j
                            · simp only [hx, ite_true]
                              rw [norm_mul, show ‖((Real.sqrt (w X) : ℂ))‖ = Real.sqrt (w X) by simp, mul_pow, Real.sq_sqrt (hw X)]
                            · simp [hx], ← show ‖Erdos821.P4Frame.cellU w cell f j‖ ^ 2 = ∑ x, if cell x = j then w x * ‖f x‖ ^ 2 else 0 by
                            classical
                            rw [EuclideanSpace.norm_sq_eq _]
                            apply Finset.sum_congr rfl
                            intro x _
                            by_cases hx : cell x = j
                            · simp only [Erdos821.P4Frame.cellU, hx, ite_true, PiLp.toLp_apply]
                              rw [norm_mul, show ‖((Real.sqrt (w x) : ℂ))‖ = Real.sqrt (w x) by simp, mul_pow, Real.sq_sqrt (hw x)]
                            · simp [Erdos821.P4Frame.cellU, hx, PiLp.toLp_apply]]
                    -- Now goal: M⁻² * ‖synth‖^2 ≤ C^2 * E_j, with ‖synth‖^2 ≤ B^2 * E_j
                    have hBM_le : B / M ≤ C := by
                      have hdiv : Fintype.card γ * δ / M ≤
                          Fintype.card γ * δ / ξ := by
                        gcongr
                      grind
                    have hsq_le : (B / M) ^ 2 ≤ C ^ 2 :=
                      pow_le_pow_left₀ (by positivity) hBM_le 2
                    have h1 : (M ^ 2)⁻¹ * ‖Erdos821.P4Frame.synthVec w cell χ f j‖ ^ 2 ≤
                        (M ^ 2)⁻¹ * (B ^ 2 * ‖Erdos821.P4Frame.cellU w cell f j‖ ^ 2) := by
                      gcongr
                    rw [show (M ^ 2)⁻¹ * (B ^ 2 * ‖Erdos821.P4Frame.cellU w cell f j‖ ^ 2) = (B / M) ^ 2 * ‖Erdos821.P4Frame.cellU w cell f j‖ ^ 2 by ring] at h1
                    calc _
                        ≤ _ := h1
                      _ ≤ _ := by
                          gcongr
                  omega
                · -- Vanishing block
                  have hzero : ∑ X : α, (if cell X = j then
                      w X * ‖Erdos821.P4Frame.frameCellApply w cell χ ξ f X‖ ^ 2 else 0) = 0 := by
                    apply Finset.sum_eq_zero
                    intro X _
                    by_cases hx : cell X = j
                    · have hMX : Erdos821.P4Frame.frameCellMass w cell (cell X) = Erdos821.P4Frame.frameCellMass w cell j := by
                        grind
                      have hlt : ¬ ξ ≤ Erdos821.P4Frame.frameCellMass w cell (cell X) := by
                        linarith
                      have hTf0 := show Erdos821.P4Frame.frameCellApply w cell χ ξ f X = 0 by
                          unfold Erdos821.P4Frame.frameCellApply Erdos821.P4Frame.frameCellKernel
                          apply Finset.sum_eq_zero
                          grind
                      simp [hTf0]
                    grind
                  rw [hzero]
                  apply mul_nonneg (sq_nonneg _)
                  apply Finset.sum_nonneg
                  intro X _
                  by_cases hx : cell X = j
                  · simp only [hx, ite_true]
                    apply mul_nonneg (hw X) (sq_nonneg _)
                  grind) j)
      omega

variable (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ) (h ξ : ℝ)

def cellApply (f : Tuple G k → ℂ) (X)  :=
  expect G k (fun D => cellKernel G k Q h ξ (product G k D) (product G k X) * f D)

theorem cell_operator_norm (δ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ)
    (f) :
    tupleNorm G k (cellApply G k Q h ξ f) ≤
      (1 + Q ^ 2 * δ / ξ) * tupleNorm G k f := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h (product G k z)
  let χ := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val (product G k z)
  have hw (z : Tuple G k) : 0 ≤ w z :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z
  have hg (j : ℤ) (hj : ξ ≤ frameCellMass w c j)
      (a b : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ z, if c z = j then (w z : ℂ) * star (χ a z) * χ b z else 0‖ ≤ δ := by
    have he : a.val ≠ b.val := by grind
    simpa only [expect, w, c, χ, mul_ite, mul_zero, mul_assoc] using hgram j hj a.val a.property b.val b.property he
  have hf := show weightedFrameNorm w (frameCellApply w c χ ξ f) ≤ (1 + (Fintype.card (↥(Erdos821.Blueprint.Analytic.primitiveCharacters Q)) : ℝ) * δ / ξ) * weightedFrameNorm w f by
      let cells := Finset.univ.image c
      let c' : Erdos821.Blueprint.Analytic.Tuple G k → ↥cells := fun x => ⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
      have heq (x : (Erdos821.Blueprint.Analytic.Tuple G k)) (j : ↥cells) : c' x = j ↔ c x = j.val := Subtype.ext_iff
      have hm (j : ↥cells) : frameCellMass w c' j = frameCellMass w c j.val := by
        simp only [frameCellMass, heq]
      have hk (D X : (Erdos821.Blueprint.Analytic.Tuple G k)) : frameCellKernel w c' χ ξ D X = frameCellKernel w c χ ξ D X := by
        simp only [frameCellKernel, hm, heq]
        rfl
      have hg (j : ↥cells) (hj : ξ ≤ frameCellMass w c' j)
          (a b : (↥(Erdos821.Blueprint.Analytic.primitiveCharacters Q))) (hab : a ≠ b) :
          ‖∑ x, if c' x = j then w x * star (χ a x) * χ b x else 0‖ ≤ δ := by
        simp only [heq]
        exact hg j.val (by grind) a b hab
      have ht := cellFrameTask_proof (Erdos821.Blueprint.Analytic.Tuple G k) _ (↥(Erdos821.Blueprint.Analytic.primitiveCharacters Q)) w c' χ ξ δ hw (fun a z => primitiveCharacterTask_proof.2 Q a.val (product G k z)) hξ hδ hg f
      have ha : frameCellApply w c' χ ξ f = frameCellApply w c χ ξ f := by
        funext X
        simp only [frameCellApply, hk]
      grind
  have hk (D X : Tuple G k) : frameCellKernel w c χ ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧
        ξ ≤ cellMass G k h (cell h (product G k X)) then
      (cellMass G k h (cell h (product G k X)) : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val (product G k D)) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        (fun a => star (charValue a (product G k D)) * charValue a (product G k X))
    · rfl
  rw [show frameCellApply w c χ ξ f = cellApply G k Q h ξ f by
      funext X
      simp only [frameCellApply, cellApply, expect, hk, w, mul_assoc]] at hf
  have hc : Fintype.card ↥(primitiveCharacters Q) ≤ (Q : ℝ) ^ 2 := by
    simpa only [Fintype.card_coe] using by
      exact_mod_cast primitiveCharacterTask_proof.1 Q
  calc
    _ ≤ _ := hf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      gcongr
