module

public import QPBT.Combining.Linearity.Defs
public import QPBT.Test.MagicSquareTheorems.Rigidity.GroundSlice

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT.MagicSquareRigidity

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

theorem heteroKron_conjTranspose {ιA ιB : Type} (M : Op ιA) (N : Op ιB) :
    (heteroKron M N)ᴴ = heteroKron Mᴴ Nᴴ := Matrix.conjTranspose_kronecker M N

theorem heteroKron_smul_left {ιA ιB : Type} (c : ℂ) (M : Op ιA) (N : Op ιB) :
    heteroKron (c • M) N = c • heteroKron M N := Matrix.smul_kronecker c M N

theorem heteroKron_smul_right {ιA ιB : Type} (c : ℂ) (M : Op ιA) (N : Op ιB) :
    heteroKron M (c • N) = c • heteroKron M N := Matrix.kronecker_smul c M N

theorem applyOperatorToState_sum {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (M : γ → Op ι) (ψ : EuclideanSpace ℂ ι) :
    applyOperatorToState (∑ c, M c) ψ = ∑ c, applyOperatorToState (M c) ψ := by
  simp [applyOperatorToState]

theorem norm_applyOperatorToState_of_isometry {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Op ι} (hU : Uᴴ * U = 1) (ψ : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState U ψ‖ = ‖ψ‖ :=
  norm_toEuclideanLin_of_conjTranspose_mul_eq_one hU ψ

theorem norm_applyOperatorToState_isometry_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Op ι} (hU : Uᴴ * U = 1) (M : Op ι) (ψ : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState (U * M) ψ‖ = ‖applyOperatorToState M ψ‖ := by
  rw [DistanceCalculus.applyOperatorToState_mul, norm_applyOperatorToState_of_isometry hU]

theorem heteroKron_comm {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Op ιA) (Y : Op ιB) :
    heteroKron X (1 : Op ιB) * heteroKron (1 : Op ιA) Y =
      heteroKron (1 : Op ιA) Y * heteroKron X (1 : Op ιB) := by
  rw [heteroKron_mul, heteroKron_mul, mul_one, one_mul, one_mul, mul_one]

def NormCloseOn {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (δ : ℝ) (M N : Op ι) : Prop :=
  ‖applyOperatorToState (M - N) ψ‖ ≤ δ

namespace NormCloseOn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ψ : EuclideanSpace ℂ ι} {δ η : ℝ} {M N P U : Op ι}

theorem symm (h : NormCloseOn ψ δ M N) : NormCloseOn ψ δ N M := by
  simpa [NormCloseOn, applyOperatorToState, norm_sub_rev] using h

theorem mono (h : NormCloseOn ψ δ M N) (hδ : δ ≤ η) : NormCloseOn ψ η M N := le_trans h hδ

theorem trans (h₁ : NormCloseOn ψ δ M N) (h₂ : NormCloseOn ψ η N P) :
    NormCloseOn ψ (δ + η) M P := by
  rw [NormCloseOn, show M - P = (M - N) + (N - P) by abel, applyOperatorToState_add_op]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem isometry_mul (hU : Uᴴ * U = 1) (h : NormCloseOn ψ δ M N) :
    NormCloseOn ψ δ (U * M) (U * N) := by
  rwa [NormCloseOn, show U * M - U * N = U * (M - N) by noncomm_ring,
    norm_applyOperatorToState_isometry_mul hU]

theorem neg (h : NormCloseOn ψ δ M N) : NormCloseOn ψ δ (-M) (-N) := by
  rw [NormCloseOn, show -M - -N = N - M by abel]; exact h.symm

theorem smul {c : ℂ} (hc : ‖c‖ = 1) (h : NormCloseOn ψ δ M N) :
    NormCloseOn ψ δ (c • M) (c • N) := by
  rw [NormCloseOn, ← smul_sub, show applyOperatorToState (c • (M - N)) ψ = c • applyOperatorToState (M - N) ψ by
    simp [applyOperatorToState], norm_smul, hc, one_mul]; exact h

theorem mul_left_subst {X X' K K' : Op ι} (hXX' : NormCloseOn ψ δ X X') (hKK' : NormCloseOn ψ η K K')
    (hX : Xᴴ * X = 1) (hX' : X'ᴴ * X' = 1) (hK' : K'ᴴ * K' = 1)
    (hcX : X * K' = K' * X) (hcX' : X' * K' = K' * X') :
    NormCloseOn ψ (η + δ + η) (X * K) (X' * K) :=
  ((isometry_mul hX hKK').trans (by
    rw [NormCloseOn, hcX, hcX']; exact isometry_mul hK' hXX')).trans (isometry_mul hX' hKK'.symm)

end NormCloseOn

def bitSign (b : ZMod 2) : ℝ := (-1 : ℝ) ^ b.val

section SignObs

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d]

def signObs (M : MIPStarRE.Quantum.Measurement α d) (f : α → ZMod 2) : Op d :=
  ∑ a, (bitSign (f a) : ℂ) • M.effect a

theorem signObs_eq_obsOf_postprocess (M : MIPStarRE.Quantum.Measurement α d) (f : α → ZMod 2) :
    signObs M f = obsOf (M.postprocess f) := by
  classical
  rw [signObs, obsOf, Measurement.postprocess_effect, Measurement.postprocess_effect,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f a) with h | h <;>
    rw [h] <;> norm_num [bitSign, ZMod.val_one, neg_one_smul]

omit [DecidableEq α] in
private theorem sum_smul_effect_mul (M : MIPStarRE.Quantum.Measurement α d)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (c e : α → ℂ) :
    (∑ a, c a • M.effect a) * (∑ a, e a • M.effect a) = ∑ a, (c a * e a) • M.effect a := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum, Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, smul_smul, (hM a).isIdempotentElem]
  · intro b _ hba
    rw [Matrix.mul_smul, mul_eq_zero_of_isProj_family hM M.sum_le_one (Ne.symm hba), smul_zero, smul_zero]
  · exact fun ha => absurd (Finset.mem_univ a) ha

omit [DecidableEq α] in
theorem signObs_mul (M : MIPStarRE.Quantum.Measurement α d)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (f g : α → ZMod 2) :
    signObs M f * signObs M g = signObs M (fun a => f a + g a) := by
  rw [signObs, signObs, sum_smul_effect_mul M hM, signObs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_mul]
  congr 2
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f a) with h1 | h1 <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (g a) with h2 | h2 <;>
    simp [h1, h2, bitSign, ZMod.val_one, show (1 + 1 : ZMod 2) = 0 by decide]

omit [DecidableEq α] in
theorem isBinaryObservable_signObs (M : MIPStarRE.Quantum.Measurement α d)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (f : α → ZMod 2) :
    IsBinaryObservable (signObs M f) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, signObs, star_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [star_smul, (hM a).isSelfAdjoint]; simp
  · rw [signObs_mul M hM, signObs]
    have h0 : ∀ a, ((bitSign (f a + f a) : ℝ) : ℂ) = 1 := fun a => by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f a) with h | h <;>
        simp [h, bitSign, show (1 + 1 : ZMod 2) = 0 by decide]
    simp_rw [h0, one_smul]; exact M.sum_eq_one

omit [DecidableEq α] in
theorem signObs_comm (M : MIPStarRE.Quantum.Measurement α d)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (f g : α → ZMod 2) :
    signObs M f * signObs M g = signObs M g * signObs M f := by
  rw [signObs_mul M hM, signObs_mul M hM]; congr 1; funext a; exact add_comm _ _

end SignObs

theorem norm_apply_joint_defect_sq_le {G : Game} (T : Strategy G) (x : G.QuestionA) (y : G.QuestionB)
    (hA : MIPStarRE.QPBT.Measurement.IsProjective (T.A x))
    (hB : MIPStarRE.QPBT.Measurement.IsProjective (T.B y))
    (coef : G.AnswerA → G.AnswerB → ℝ) (E : G.AnswerA → G.AnswerB → Prop) [DecidableRel E]
    (hbound : ∀ a b, coef a b ^ 2 ≤ 4) (hsupp : ∀ a b, ¬ E a b → coef a b = 0) :
    ‖applyOperatorToState
        (∑ a : G.AnswerA, ∑ b : G.AnswerB, ((coef a b : ℝ) : ℂ) •
          heteroKron ((T.A x).effect a) ((T.B y).effect b)) T.ψ‖ ^ 2 ≤
      4 * outcomeEventWeight T x y E := by
  classical
  let J : MIPStarRE.Quantum.Measurement (G.AnswerA × G.AnswerB) (T.ιA × T.ιB) :=
    Measurement.ofSumEqOne (fun ab => heteroKron ((T.A x).effect ab.1) ((T.B y).effect ab.2))
      (fun ab => kronecker_nonneg ((T.A x).pos ab.1) ((T.B y).pos ab.2)) (by
        rw [Fintype.sum_prod_type]
        calc ∑ a, ∑ b, heteroKron ((T.A x).effect a) ((T.B y).effect b)
            = ∑ a, heteroKron ((T.A x).effect a) (∑ b, (T.B y).effect b) :=
              Finset.sum_congr rfl fun a _ => (heteroKron_finset_sum_right _ _ _).symm
          _ = heteroKron (∑ a, (T.A x).effect a) 1 := by rw [(T.B y).sum_eq_one, heteroKron_finset_sum_left]
          _ = 1 := by rw [(T.A x).sum_eq_one, heteroKron_one_one])
  have hJproj : MIPStarRE.QPBT.Measurement.IsProjective J := fun ab =>
    LDT.MakingMeasurementsProjective.isProj_kronecker (hA ab.1) (hB ab.2)
  have hcol : (∑ a, ∑ b, ((coef a b : ℝ) : ℂ) • heteroKron ((T.A x).effect a) ((T.B y).effect b)) =
      ∑ ab : G.AnswerA × G.AnswerB, ((coef ab.1 ab.2 : ℝ) : ℂ) • J.effect ab := by
    rw [Fintype.sum_prod_type]; rfl
  have hsa : (∑ ab : G.AnswerA × G.AnswerB, ((coef ab.1 ab.2 : ℝ) : ℂ) • J.effect ab)ᴴ =
      ∑ ab : G.AnswerA × G.AnswerB, ((coef ab.1 ab.2 : ℝ) : ℂ) • J.effect ab := by
    rw [← Matrix.star_eq_conjTranspose, star_sum]
    exact Finset.sum_congr rfl fun ab _ => by rw [star_smul, (hJproj ab).isSelfAdjoint]; simp
  rw [hcol, norm_applyOperatorToState_sq, hsa, sum_smul_effect_mul J hJproj]
  simp_rw [← Complex.ofReal_mul, ← sq]
  rw [applyOperatorToState_sum, inner_sum, Complex.re_sum]
  calc ∑ ab : G.AnswerA × G.AnswerB, (inner ℂ T.ψ (applyOperatorToState (((coef ab.1 ab.2 ^ 2 : ℝ) : ℂ) • J.effect ab) T.ψ)).re
      ≤ ∑ ab : G.AnswerA × G.AnswerB, if E ab.1 ab.2 then 4 * outcomeWeight T x y ab.1 ab.2 else 0 := by
        refine Finset.sum_le_sum fun ab _ => ?_
        rw [show applyOperatorToState (((coef ab.1 ab.2 ^ 2 : ℝ) : ℂ) • J.effect ab) T.ψ =
          ((coef ab.1 ab.2 ^ 2 : ℝ) : ℂ) • applyOperatorToState (J.effect ab) T.ψ by simp [applyOperatorToState],
          inner_smul_right]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change coef ab.1 ab.2 ^ 2 * outcomeWeight T x y ab.1 ab.2 ≤ _
        by_cases hE : E ab.1 ab.2
        · simp [hE]; exact mul_le_mul_of_nonneg_right (hbound ab.1 ab.2) (outcomeWeight_nonneg T x y ab.1 ab.2)
        · simp [hE, hsupp ab.1 ab.2 hE]
    _ = 4 * outcomeEventWeight T x y E := by
        rw [Fintype.sum_prod_type, outcomeEventWeight, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by by_cases hE : E a b <;> simp [hE]

theorem joint_expand {G : Game} (T : Strategy G) (x : G.QuestionA) (y : G.QuestionB)
    (u : G.AnswerA → ℂ) (v : G.AnswerB → ℂ) :
    heteroKron (∑ a, u a • (T.A x).effect a) (∑ b, v b • (T.B y).effect b) =
      ∑ a, ∑ b, (u a * v b) • heteroKron ((T.A x).effect a) ((T.B y).effect b) := by
  rw [heteroKron_finset_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [heteroKron_smul_left, heteroKron_finset_sum_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [heteroKron_smul_right, smul_smul]

theorem smul_one_eq_sum_smul_effect {α d : Type} [Fintype α] [Fintype d] [DecidableEq d]
    (M : MIPStarRE.Quantum.Measurement α d) (s : ℂ) :
    s • (1 : Op d) = ∑ a, s • M.effect a := by rw [← Finset.smul_sum, M.sum_eq_one]

end

end MIPStarRE.QPBT.MagicSquareRigidity
