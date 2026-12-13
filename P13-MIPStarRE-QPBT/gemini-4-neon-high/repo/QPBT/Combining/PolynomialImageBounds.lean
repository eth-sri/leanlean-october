module

public import MIPStarRE.LDT.Preliminaries.Polynomials
public import QPBT.Combining.Points
public import QPBT.Games.Sandwich
public import QPBT.Test.MagicSquareTheorems.Rigidity.GroundSlice

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum DistanceCalculus

noncomputable section

namespace PolynomialImageBounds

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

def orderedIndicator (X Z : Quantum.Measurement F ι) (α β a : F) : Op ι :=
  ∑ bc : F × F, if α * bc.1 + β * bc.2 = a then X.effect bc.1 * Z.effect bc.2 else 0

private def diagFilter (X Z : Quantum.Measurement F ι) (P : F × F → Prop) [DecidablePred P] : Op ι :=
  ∑ bc : F × F, if P bc then Z.effect bc.2 * X.effect bc.1 * Z.effect bc.2 else 0

private theorem filtered_gram (X Z : Quantum.Measurement F ι) (hX : Measurement.IsProjective X)
    (α β a : F) (hβ : β ≠ 0) (P : F × F → Prop) [DecidablePred P]
    (hP : ∀ bc, P bc → α * bc.1 + β * bc.2 = a) :
    let T : Op ι := ∑ bc : F × F, if P bc then X.effect bc.1 * Z.effect bc.2 else 0
    Tᴴ * T = diagFilter X Z P := by
  dsimp only; unfold diagFilter
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun bc _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single bc]
  · split_ifs with h
    · simp only [Matrix.conjTranspose_mul, measurement_effect_hermitian]
      rw [mul_assoc (Z.effect bc.2), ← mul_assoc (X.effect bc.1), (hX bc.1).isIdempotentElem.eq, ← mul_assoc]
    · simp
  · intro bc' _ hne
    split_ifs with h h'
    · have hb : bc.1 ≠ bc'.1 := fun hb => hne (Prod.ext hb (mul_left_cancel₀ hβ <|
        add_left_cancel (a := α * bc.1) (by simpa only [hb] using (hP _ h).trans (hP _ h').symm))).symm
      simp only [Matrix.conjTranspose_mul, measurement_effect_hermitian]
      rw [show Z.effect bc.2 * X.effect bc.1 * (X.effect bc'.1 * Z.effect bc'.2) =
          Z.effect bc.2 * (X.effect bc.1 * X.effect bc'.1) * Z.effect bc'.2 by simp only [mul_assoc],
        projective_effect_mul_effect_eq_zero X hX hb, mul_zero, zero_mul]
    · simp
    · simp
    · simp
  · simp

private theorem diagFilter_bounds (X Z : Quantum.Measurement F ι) (hZ : Measurement.IsProjective Z)
    (P : F × F → Prop) [DecidablePred P] :
    0 ≤ diagFilter X Z P ∧ diagFilter X Z P ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := pastedMeasurement_isMeasurement X Z hZ
  refine ⟨Finset.sum_nonneg fun bc _ => by split_ifs; exacts [hpos bc, le_rfl],
    (Finset.sum_le_sum fun bc _ => by split_ifs; exacts [le_rfl, hpos bc]).trans hsum.le⟩

private theorem orderedIndicator_gram_le_one (X Z : Quantum.Measurement F ι)
    (hX : Measurement.IsProjective X) (hZ : Measurement.IsProjective Z) (α β a : F) :
    (orderedIndicator X Z α β a)ᴴ * orderedIndicator X Z α β a ≤ 1 := by
  by_cases hβ : β = 0
  · subst β
    have h0 : orderedIndicator X Z α 0 a = (X.postprocess (fun b => α * b)).effect a := by
      rw [orderedIndicator, Fintype.sum_prod_type, Quantum.Measurement.postprocess_effect, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : α * b = a
      · simp only [zero_mul, add_zero, h, if_true, ← Finset.mul_sum, Z.sum_eq_one, mul_one]
      · simp [h]
    rw [h0, measurement_effect_hermitian,
      (SandwichProduct.postprocess_isProjective X hX (fun b => α * b) a).isIdempotentElem.eq]
    exact measurement_effect_le_one _ _
  · rw [orderedIndicator, filtered_gram X Z hX α β a hβ _ fun _ h => h]
    exact (diagFilter_bounds X Z hZ _).2

private theorem orderedIndicator_norm_sq_le_diag_add (X Z : Quantum.Measurement F ι)
    (hX : Measurement.IsProjective X) (hZ : Measurement.IsProjective Z)
    (α β a : F) (ψ : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState (orderedIndicator X Z α β a) ψ‖ ^ 2 ≤
      stateQForm ψ (diagFilter X Z fun bc => α * bc.1 + β * bc.2 = a) +
        if β = 0 then ‖ψ‖ ^ 2 else 0 := by
  by_cases hβ : β = 0
  · rw [if_pos hβ, MagicSquareRigidity.norm_applyOperatorToState_sq]
    have h1 : stateQForm ψ ((orderedIndicator X Z α β a)ᴴ * orderedIndicator X Z α β a) ≤ ‖ψ‖ ^ 2 := by
      rw [← stateQForm_one ψ]; exact quadratic_form_mono (orderedIndicator_gram_le_one X Z hX hZ α β a) ψ
    have h2 := stateQForm_nonneg ψ (diagFilter_bounds X Z hZ (fun bc => α * bc.1 + β * bc.2 = a)).1
    change stateQForm ψ _ ≤ _
    linarith
  · rw [if_neg hβ, add_zero, MagicSquareRigidity.norm_applyOperatorToState_sq]
    change stateQForm ψ ((orderedIndicator X Z α β a)ᴴ * orderedIndicator X Z α β a) ≤ _
    rw [orderedIndicator, filtered_gram X Z hX α β a hβ _ fun _ h => h]

private theorem avg_second_zero (c : ℝ) :
    avgOver (uniformDistribution (Fin 2 → F)) (fun v => if v 1 = 0 then c else 0) =
      (Fintype.card F : ℝ)⁻¹ * c := by
  change avgOver (uniformDistribution (Fin 2 → F))
    (fun v => if ((finTwoArrowEquiv F) v).2 = 0 then c else 0) = _
  rw [avgOver_uniform_equiv (finTwoArrowEquiv F)]
  simp only [Equiv.apply_symm_apply]
  rw [avgOver_uniform_snd (fun β : F => if β = 0 then c else 0)]
  simp [avgOver_uniform_eq_inv_card_mul_sum]

private theorem diagFilter_stateQForm (X Z : Quantum.Measurement F ι) (ψ : EuclideanSpace ℂ ι)
    (P : F × F → Prop) [DecidablePred P] :
    stateQForm ψ (diagFilter X Z P) =
      ∑ bc : F × F, (if P bc then (1 : ℝ) else 0) *
        stateQForm ψ (Z.effect bc.2 * X.effect bc.1 * Z.effect bc.2) := by
  rw [diagFilter, stateQForm_finset_sum]
  refine Finset.sum_congr rfl fun bc _ => ?_
  split_ifs <;> simp [stateQForm, applyOperatorToState]

private theorem sum_pasted_stateQForm (X Z : Quantum.Measurement F ι)
    (hZ : Measurement.IsProjective Z) (ψ : EuclideanSpace ℂ ι) :
    ∑ bc : F × F, stateQForm ψ (Z.effect bc.2 * X.effect bc.1 * Z.effect bc.2) = ‖ψ‖ ^ 2 := by
  rw [← stateQForm_one ψ, ← (pastedMeasurement_isMeasurement X Z hZ).2, stateQForm_finset_sum]; rfl

theorem sum_projective_state_norm_sq {Γ : Type*} [Fintype Γ]
    (S : Quantum.Measurement Γ ι) (hS : Measurement.IsProjective S) (ψ : EuclideanSpace ℂ ι) :
    ∑ g : Γ, ‖applyOperatorToState (S.effect g) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [MagicSquareRigidity.norm_applyOperatorToState_sq, measurement_effect_hermitian,
    fun g => (hS g).isIdempotentElem.eq]
  change (∑ g : Γ, stateQForm ψ (S.effect g)) = ‖ψ‖ ^ 2
  rw [← stateQForm_finset_sum, S.sum_eq_one, stateQForm_one]

omit [DecidableEq ι] in
theorem sum_mass_le_residual_add_image {Γ : Type*} (s : Finset Γ)
    (ψ A : Γ → EuclideanSpace ℂ ι) :
    ∑ g ∈ s, ‖ψ g‖ ^ 2 ≤
      2 * ∑ g ∈ s, ‖ψ g - A g‖ ^ 2 + 2 * ∑ g ∈ s, ‖A g‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le (ψ g - A g) (A g)) 2
  nlinarith [sq_nonneg (‖ψ g - A g‖ - ‖A g‖)]

private theorem avg_eval_eq_le {n D : ℕ} (p r : MvPolynomial (Fin n) F)
    (hne : p ≠ r) (hp : p.totalDegree ≤ D) (hr : r.totalDegree ≤ D) :
    avgOver (uniformDistribution (Fin n → F))
      (fun u => if MvPolynomial.eval u p = MvPolynomial.eval u r then 1 else 0) ≤
      (D : ℝ) / Fintype.card F := by
  have hsz := Preliminaries.schwartzZippel_totalDegree hne hp hr
  calc _ = (Preliminaries.polynomialAgreementProbability n F p r : ℝ) := by
        simp [avgOver_uniform_eq_inv_card_mul_sum, Preliminaries.polynomialAgreementProbability,
          div_eq_mul_inv, mul_comm]
    _ ≤ (((D : ℚ≥0) / Fintype.card F : ℚ≥0) : ℝ) := by exact_mod_cast hsz
    _ = _ := by simp

theorem nonlinear_mass_le_ordered_error {n : ℕ} {Γ : Type*}
    (s : Finset Γ) (p : Γ → MvPolynomial (Fin 2) (MvPolynomial (Fin n) F))
    (hp : ∀ g ∈ s, ¬ ∃ r t : MvPolynomial (Fin n) F,
      p g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1)
    (X Z : (Fin n → F) → Quantum.Measurement F ι)
    (hX : ∀ u, Measurement.IsProjective (X u))
    (hZ : ∀ u, Measurement.IsProjective (Z u)) (ψ : Γ → EuclideanSpace ℂ ι) :
    ∑ g ∈ s, ‖ψ g‖ ^ 2 ≤
      2 * avgOver (uniformDistribution (Fin n → F)) (fun u =>
        avgOver (uniformDistribution (Fin 2 → F)) (fun v => ∑ g ∈ s,
          ‖ψ g - applyOperatorToState (orderedIndicator (X u) (Z u) (v 0) (v 1)
            (MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (p g)))) (ψ g)‖ ^ 2)) +
      2 * ∑ g ∈ s,
        (((p g).support.sup fun e => ((p g).coeff e).totalDegree) +
          max 1 (p g).totalDegree + 1 : ℕ) / (Fintype.card F : ℝ) * ‖ψ g‖ ^ 2 := by
  classical
  have hsingle (g : Γ) (hg : g ∈ s) :
      avgOver (uniformDistribution (Fin n → F)) (fun u =>
        avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
          ‖applyOperatorToState (orderedIndicator (X u) (Z u) (v 0) (v 1)
            (MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (p g)))) (ψ g)‖ ^ 2)) ≤
        (((p g).support.sup fun e => ((p g).coeff e).totalDegree) +
          max 1 (p g).totalDegree + 1 : ℕ) / (Fintype.card F : ℝ) * ‖ψ g‖ ^ 2 := by
    have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
      simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    have ⟨e, he0, he1, he⟩ : ∃ e : Fin 2 →₀ ℕ, e ≠ Finsupp.single 0 1 ∧
        e ≠ Finsupp.single 1 1 ∧ (p g).coeff e ≠ 0 := by
      by_contra! h
      refine hp g hg ⟨(p g).coeff (Finsupp.single 0 1), (p g).coeff (Finsupp.single 1 1), ?_⟩
      ext e
      by_cases h0 : e = Finsupp.single 0 1
      · subst h0; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01.symm]
      · by_cases h1 : e = Finsupp.single 1 1
        · subst h1; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01]
        · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Ne.symm h0, Ne.symm h1, h e h0 h1]
    let f (u : Fin n → F) (v : Fin 2 → F) := MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (p g))
    let D := (p g).support.sup fun e => ((p g).coeff e).totalDegree
    let E : ℝ := (max 1 (p g).totalDegree : ℕ) / (Fintype.card F : ℝ)
    have hdiag : avgOver (uniformDistribution (Fin n → F)) (fun u =>
        avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
          stateQForm (ψ g) (diagFilter (X u) (Z u) fun bc => v 0 * bc.1 + v 1 * bc.2 = f u v))) ≤
        (D + max 1 (p g).totalDegree : ℕ) / (Fintype.card F : ℝ) * ‖ψ g‖ ^ 2 := by
      have hbad : avgOver (uniformDistribution (Fin n → F))
          (fun u => if MvPolynomial.eval u ((p g).coeff e) = 0 then 1 else 0) ≤
            (D : ℝ) / Fintype.card F := by
        simpa using avg_eval_eq_le ((p g).coeff e) 0 he
          (Finset.le_sup (f := fun j => ((p g).coeff j).totalDegree) (MvPolynomial.mem_support_iff.mpr he)) (by simp)
      calc
        _ ≤ avgOver (uniformDistribution (Fin n → F)) (fun u =>
              (if MvPolynomial.eval u ((p g).coeff e) = 0 then 1 else 0) * ‖ψ g‖ ^ 2 + E * ‖ψ g‖ ^ 2) := by
          refine avgOver_mono _ _ _ fun u => ?_
          by_cases hu : MvPolynomial.eval u ((p g).coeff e) = 0
          · simp only [hu, if_true, one_mul]
            refine (avgOver_uniform_le_const _ _ fun v => ?_).trans
              (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
            rw [← stateQForm_one (ψ g)]; exact quadratic_form_mono (diagFilter_bounds _ _ (hZ u) _).2 _
          · simp only [hu, if_false, zero_mul, zero_add]
            simp_rw [diagFilter_stateQForm, avgOver_sum, avgOver_mul_const]
            rw [← sum_pasted_stateQForm (X u) (Z u) (hZ u) (ψ g), Finset.mul_sum]
            refine Finset.sum_le_sum fun bc _ => mul_le_mul_of_nonneg_right ?_
              (stateQForm_nonneg _ ((pastedMeasurement_isMeasurement (X u) (Z u) (hZ u)).1 bc))
            have hne : MvPolynomial.map (MvPolynomial.eval u) (p g) ≠
                MvPolynomial.C bc.1 * MvPolynomial.X 0 + MvPolynomial.C bc.2 * MvPolynomial.X 1 := fun h =>
              hu (by simpa [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
                he0.symm, he1.symm] using congrArg (fun q => q.coeff e) h)
            have hlin : (MvPolynomial.C bc.1 * MvPolynomial.X (0 : Fin 2) +
                MvPolynomial.C bc.2 * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_add _ _).trans (max_le
                ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
                ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
            have hdeg : (MvPolynomial.map (MvPolynomial.eval u) (p g)).totalDegree ≤ (p g).totalDegree :=
              Finset.sup_mono (MvPolynomial.support_map_subset _ _)
            simpa [f, E, mul_comm, eq_comm] using avg_eval_eq_le _ _ hne
              (hdeg.trans (le_max_right 1 _)) (hlin.trans (le_max_left 1 _))
        _ ≤ (D : ℝ) / Fintype.card F * ‖ψ g‖ ^ 2 + E * ‖ψ g‖ ^ 2 := by
          rw [avgOver_add, avgOver_mul_const, avgOver_uniform_const]
          exact add_le_add (mul_le_mul_of_nonneg_right hbad (sq_nonneg _)) le_rfl
        _ = _ := by dsimp [D, E]; push_cast; ring
    have hord := avgOver_mono (uniformDistribution (Fin n → F)) _ _ fun u =>
      avgOver_mono (uniformDistribution (Fin 2 → F)) _ _ fun v =>
        orderedIndicator_norm_sq_le_diag_add (X u) (Z u) (hX u) (hZ u) (v 0) (v 1) (f u v) (ψ g)
    simp_rw [avgOver_add, avg_second_zero, avgOver_uniform_const] at hord
    exact hord.trans ((add_le_add hdiag le_rfl).trans (le_of_eq (by push_cast; ring)))
  let A (u : Fin n → F) (v : Fin 2 → F) (g : Γ) :=
    applyOperatorToState (orderedIndicator (X u) (Z u) (v 0) (v 1)
      (MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (p g)))) (ψ g)
  have havg := avgOver_mono (uniformDistribution (Fin n → F)) _ _ fun u =>
    avgOver_mono (uniformDistribution (Fin 2 → F)) _ _ fun v =>
      sum_mass_le_residual_add_image s ψ (A u v)
  simp only [avgOver_uniform_const, avgOver_add, avgOver_const_mul] at havg
  have hnorm : avgOver (uniformDistribution (Fin n → F)) (fun u =>
      avgOver (uniformDistribution (Fin 2 → F)) (fun v => ∑ g ∈ s, ‖A u v g‖ ^ 2)) ≤
      ∑ g ∈ s, (((p g).support.sup fun e => ((p g).coeff e).totalDegree) +
        max 1 (p g).totalDegree + 1 : ℕ) / (Fintype.card F : ℝ) * ‖ψ g‖ ^ 2 := by
    simp_rw [avgOver_finset_sum]; exact Finset.sum_le_sum hsingle
  linarith

theorem avg_orderedIndicator_norm_sq_le_of_nonconstant {n k C D : ℕ}
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin k) F))
    (hp : ¬ ∃ r, p = MvPolynomial.C r)
    (hcoeff : ∀ e, (p.coeff e).totalDegree ≤ C) (hdegree : p.totalDegree ≤ D)
    (r : (Fin n → F) → (Fin k → F) → F)
    (X : (Fin n → F) → Quantum.Measurement F ι)
    (Z : (Fin k → F) → Quantum.Measurement F ι)
    (hX : ∀ x, Measurement.IsProjective (X x))
    (hZ : ∀ z, Measurement.IsProjective (Z z)) (ψ : EuclideanSpace ℂ ι) :
    avgOver (uniformDistribution (Fin k → F)) (fun z =>
      avgOver (uniformDistribution (Fin n → F)) (fun x =>
        avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
          ‖applyOperatorToState (orderedIndicator (X x) (Z z) (v 0) (v 1)
            (v 0 * r x z + v 1 *
              MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p))) ψ‖ ^ 2))) ≤
      ((C + D + 2 : ℕ) : ℝ) / Fintype.card F * ‖ψ‖ ^ 2 := by
  classical
  have ⟨e, he, hc⟩ : ∃ e : Fin n →₀ ℕ, e ≠ 0 ∧ p.coeff e ≠ 0 := by
    by_contra! h; refine hp ⟨p.coeff 0, ?_⟩; ext e
    by_cases he : e = 0
    · simp [he]
    · simp [MvPolynomial.coeff_C, Ne.symm he, h e he]
  have hbad : avgOver (uniformDistribution (Fin k → F))
      (fun z => if MvPolynomial.eval z (p.coeff e) = 0 then 1 else 0) ≤ (C : ℝ) / Fintype.card F := by
    simpa using avg_eval_eq_le (p.coeff e) 0 hc (hcoeff e) (by simp)
  have hlin (z : Fin k → F) (x : Fin n → F) :
      avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
        ‖applyOperatorToState (orderedIndicator (X x) (Z z) (v 0) (v 1)
          (v 0 * r x z + v 1 * MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p))) ψ‖ ^ 2) ≤
        2 * (Fintype.card F : ℝ)⁻¹ * ‖ψ‖ ^ 2 +
          stateQForm ψ ((Z z).effect (MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p))) := by
    let t := MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p)
    have h1 := avgOver_mono (uniformDistribution (Fin 2 → F)) _ _ fun v =>
      orderedIndicator_norm_sq_le_diag_add (X x) (Z z) (hX x) (hZ z) (v 0) (v 1) (v 0 * r x z + v 1 * t) ψ
    rw [avgOver_add, avg_second_zero] at h1
    have hdiag : avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
        stateQForm ψ (diagFilter (X x) (Z z) fun bc => v 0 * bc.1 + v 1 * bc.2 = v 0 * r x z + v 1 * t)) ≤
        (Fintype.card F : ℝ)⁻¹ * ‖ψ‖ ^ 2 + stateQForm ψ ((Z z).effect t * (X x).effect (r x z) * (Z z).effect t) := by
      simp_rw [diagFilter_stateQForm, avgOver_sum, avgOver_mul_const]
      calc
        _ ≤ ∑ bc : F × F, ((Fintype.card F : ℝ)⁻¹ + if bc = (r x z, t) then 1 else 0) *
              stateQForm ψ ((Z z).effect bc.2 * (X x).effect bc.1 * (Z z).effect bc.2) := by
          refine Finset.sum_le_sum fun bc _ => mul_le_mul_of_nonneg_right ?_
            (stateQForm_nonneg _ ((pastedMeasurement_isMeasurement (X x) (Z z) (hZ z)).1 bc))
          rw [avgOver_uniform_equiv (finTwoArrowEquiv F)]
          erw [affine_collision_average bc (r x z, t)]
          split_ifs <;> simp
        _ = _ := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_pasted_stateQForm (X x) (Z z) (hZ z) ψ]; simp
    have hdrop : stateQForm ψ ((Z z).effect t * (X x).effect (r x z) * (Z z).effect t) ≤
        stateQForm ψ ((Z z).effect t) := quadratic_form_mono (by
      simpa only [Matrix.star_eq_conjTranspose, measurement_effect_hermitian, mul_one,
        (hZ z t).isIdempotentElem.eq] using
        star_left_conjugate_le_conjugate (measurement_effect_le_one (X x) (r x z)) ((Z z).effect t)) ψ
    linarith
  have hfiber : avgOver (uniformDistribution (Fin k → F)) (fun z =>
      avgOver (uniformDistribution (Fin n → F)) (fun x =>
        stateQForm ψ ((Z z).effect (MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p))))) ≤
      ((C + D : ℕ) : ℝ) / Fintype.card F * ‖ψ‖ ^ 2 := by
    calc
      _ ≤ avgOver (uniformDistribution (Fin k → F)) (fun z =>
            (if MvPolynomial.eval z (p.coeff e) = 0 then 1 else 0) * ‖ψ‖ ^ 2 +
              (D : ℝ) / Fintype.card F * ‖ψ‖ ^ 2) := by
        refine avgOver_mono _ _ _ fun z => ?_
        have hsum : ∑ b : F, stateQForm ψ ((Z z).effect b) = ‖ψ‖ ^ 2 := by
          rw [← stateQForm_finset_sum, (Z z).sum_eq_one, stateQForm_one]
        by_cases hz : MvPolynomial.eval z (p.coeff e) = 0
        · simp only [hz, if_true, one_mul]
          refine (avgOver_uniform_le_const _ _ fun x => ?_).trans
            (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
          rw [← stateQForm_one ψ]; exact quadratic_form_mono (measurement_effect_le_one _ _) ψ
        · simp only [hz, if_false, zero_mul, zero_add]
          have heval (x : Fin n → F) :
              stateQForm ψ ((Z z).effect (MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p))) =
              ∑ b : F, (if MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z) p) = b then 1 else 0) *
                stateQForm ψ ((Z z).effect b) := by simp
          simp_rw [heval, avgOver_sum, avgOver_mul_const]
          rw [← hsum, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_
            (stateQForm_nonneg _ ((Z z).pos b))
          have hne : MvPolynomial.map (MvPolynomial.eval z) p ≠ MvPolynomial.C b := fun h =>
            hz (by simpa [MvPolynomial.coeff_map, MvPolynomial.coeff_C, he.symm] using
              congrArg (fun q => q.coeff e) h)
          simpa using avg_eval_eq_le _ (MvPolynomial.C b) hne
            ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hdegree) (by simp)
      _ ≤ (C : ℝ) / Fintype.card F * ‖ψ‖ ^ 2 + (D : ℝ) / Fintype.card F * ‖ψ‖ ^ 2 := by
        rw [avgOver_add, avgOver_mul_const, avgOver_uniform_const]
        exact add_le_add (mul_le_mul_of_nonneg_right hbad (sq_nonneg _)) le_rfl
      _ = _ := by push_cast; ring
  have htop := avgOver_mono (uniformDistribution (Fin k → F)) _ _ fun z =>
    avgOver_mono (uniformDistribution (Fin n → F)) _ _ fun x => hlin z x
  simp_rw [avgOver_add, avgOver_uniform_const] at htop
  exact htop.trans ((add_le_add le_rfl hfiber).trans (le_of_eq (by push_cast; ring)))

theorem point_mismatch_le_ordered_error (X Z : Quantum.Measurement F ι)
    (hX : Measurement.IsProjective X) (hZ : Measurement.IsProjective Z)
    (r t : F) (ψ : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState (1 - X.effect r) ψ‖ ^ 2 ≤
      2 * avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
        ‖ψ - applyOperatorToState
          (orderedIndicator X Z (v 0) (v 1) (v 0 * r + v 1 * t)) ψ‖ ^ 2) +
      4 * (Fintype.card F : ℝ)⁻¹ * ‖ψ‖ ^ 2 := by
  classical
  have hproj := MagicSquareRigidity.conjTranspose_mul_le_one_of_isProj (hX r).one_sub
  have hwrong : avgOver (uniformDistribution (Fin 2 → F)) (fun v =>
      ‖applyOperatorToState ((1 - X.effect r) *
        orderedIndicator X Z (v 0) (v 1) (v 0 * r + v 1 * t)) ψ‖ ^ 2) ≤
      2 * (Fintype.card F : ℝ)⁻¹ * ‖ψ‖ ^ 2 := by
    have hpt (v : Fin 2 → F) :
        ‖applyOperatorToState ((1 - X.effect r) *
          orderedIndicator X Z (v 0) (v 1) (v 0 * r + v 1 * t)) ψ‖ ^ 2 ≤
        (if v 1 = 0 then ‖ψ‖ ^ 2 else 0) +
          stateQForm ψ (diagFilter X Z fun bc => v 0 * bc.1 + v 1 * bc.2 = v 0 * r + v 1 * t ∧ bc.1 ≠ r) := by
      by_cases hv : v 1 = 0
      · rw [if_pos hv]
        refine (pow_le_pow_left₀ (norm_nonneg _) (by
          rw [applyOperatorToState_mul]
          exact (MagicSquareRigidity.norm_applyOperatorToState_le hproj _).trans
            (MagicSquareRigidity.norm_applyOperatorToState_le
              (orderedIndicator_gram_le_one X Z hX hZ _ _ _) ψ)) 2).trans
          (le_add_of_nonneg_right (stateQForm_nonneg _ (diagFilter_bounds X Z hZ _).1))
      · rw [if_neg hv, zero_add, MagicSquareRigidity.norm_applyOperatorToState_sq]
        have hexp : (1 - X.effect r) * orderedIndicator X Z (v 0) (v 1) (v 0 * r + v 1 * t) =
            ∑ bc : F × F, if v 0 * bc.1 + v 1 * bc.2 = v 0 * r + v 1 * t ∧ bc.1 ≠ r then
              X.effect bc.1 * Z.effect bc.2 else 0 := by
          rw [orderedIndicator, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bc _ => ?_
          by_cases h1 : v 0 * bc.1 + v 1 * bc.2 = v 0 * r + v 1 * t
          · by_cases h2 : bc.1 = r
            · simp [h2, ← mul_assoc, sub_mul, (hX r).isIdempotentElem.eq]
            · simp [h1, h2, ← mul_assoc, sub_mul, projective_effect_mul_effect_eq_zero X hX (Ne.symm h2)]
          · simp [h1]
        change stateQForm ψ _ ≤ _
        rw [hexp, filtered_gram X Z hX (v 0) (v 1) (v 0 * r + v 1 * t) hv _ fun _ h => h.1]
    have h := avgOver_mono (uniformDistribution (Fin 2 → F)) _ _ hpt
    simp_rw [avgOver_add, avg_second_zero, diagFilter_stateQForm, avgOver_sum, avgOver_mul_const] at h
    refine h.trans ?_
    have hc : ∑ bc : F × F,
        (avgOver (uniformDistribution (Fin 2 → F)) fun v =>
          if v 0 * bc.1 + v 1 * bc.2 = v 0 * r + v 1 * t ∧ bc.1 ≠ r then (1 : ℝ) else 0) *
          stateQForm ψ (Z.effect bc.2 * X.effect bc.1 * Z.effect bc.2) ≤
        ∑ bc : F × F, (Fintype.card F : ℝ)⁻¹ *
          stateQForm ψ (Z.effect bc.2 * X.effect bc.1 * Z.effect bc.2) :=
      Finset.sum_le_sum fun bc _ => mul_le_mul_of_nonneg_right (by
        by_cases hb : bc.1 = r
        · simp [hb, avgOver_uniform_const]
        · rw [avgOver_uniform_equiv (finTwoArrowEquiv F)]
          simpa [finTwoArrowEquiv, hb, show bc ≠ (r, t) from fun h => hb (congrArg Prod.fst h)] using
            (affine_collision_average bc (r, t)).le)
        (stateQForm_nonneg _ ((pastedMeasurement_isMeasurement X Z hZ).1 bc))
    rw [← Finset.mul_sum, sum_pasted_stateQForm X Z hZ ψ] at hc
    linarith
  have havg := avgOver_mono (uniformDistribution (Fin 2 → F)) _ _ fun v => by
    let T := orderedIndicator X Z (v 0) (v 1) (v 0 * r + v 1 * t)
    have h := sum_mass_le_residual_add_image (Finset.univ : Finset Unit)
      (fun _ => applyOperatorToState (1 - X.effect r) ψ)
      (fun _ => applyOperatorToState ((1 - X.effect r) * T) ψ)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    have hc : ‖applyOperatorToState (1 - X.effect r) ψ - applyOperatorToState ((1 - X.effect r) * T) ψ‖ ≤
        ‖ψ - applyOperatorToState T ψ‖ := by
      rw [applyOperatorToState_mul, show applyOperatorToState (1 - X.effect r) ψ -
          applyOperatorToState (1 - X.effect r) (applyOperatorToState T ψ) =
          applyOperatorToState (1 - X.effect r) (ψ - applyOperatorToState T ψ) by
        simp only [applyOperatorToState, map_sub]]
      exact MagicSquareRigidity.norm_applyOperatorToState_le hproj _
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by norm_num)) le_rfl)
  simp only [avgOver_uniform_const, avgOver_add, avgOver_const_mul] at havg
  linarith

end PolynomialImageBounds

private theorem projective_refinement_ordered_dist_le {X Γ α ι : Type*}
    [Fintype X] [DecidableEq X] [Fintype Γ] [DecidableEq Γ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (μ : Distribution X) (R : Measurement Γ ι) (hR : Measurement.IsProjective R)
    (ev : X → Γ → α) (A B : X → Measurement α ι) (T : X → α → Op ι)
    (ψ : EuclideanSpace ℂ ι) (eta d1 d2 : ℝ)
    (hpoint : consistencyDefect μ (fun x a => (R.postprocess (ev x)).effect a) (fun x a => (B x).effect a) ψ ≤ eta)
    (hself : opFamilyDistSq μ (fun x a => (B x).effect a) (fun x a => (A x).effect a) ψ ≤ d1)
    (horder : opFamilyDistSq μ (fun x a => (A x).effect a) T ψ ≤ d2) :
    opFamilyDistSq μ (fun _ g => R.effect g) (fun x g => R.effect g * T x (ev x g)) ψ ≤
      4 * eta + 4 * d1 + 4 * d2 := by
  have hlift (U V : X → α → Op ι) :
      opFamilyDistSq μ (fun x g => R.effect g * U x (ev x g)) (fun x g => R.effect g * V x (ev x g)) ψ ≤
        opFamilyDistSq μ U V ψ := avgOver_mono _ _ _ fun x => by
    simpa only [mul_sub] using sum_norm_mul_funIndexed_apply_le (ev x) R.effect
      (fun a => U x a - V x a) ψ (measurement_sum_adjoint_mul_le_one R)
  have hinsert : opFamilyDistSq μ (fun _ g => R.effect g) (fun x g => R.effect g * (B x).effect (ev x g)) ψ ≤ 2 * eta := by
    have h := hlift (fun x a => (R.postprocess (ev x)).effect a) (fun x a => (B x).effect a)
    simp only [effect_mul_postprocess_effect_self R hR] at h
    exact h.trans ((opFamilyDistSq_le_two_mul_consistencyDefect μ (fun x => R.postprocess (ev x)) B ψ).trans
      (mul_le_mul_of_nonneg_left hpoint (by norm_num)))
  have h := opFamilyDistSq_le_of_le_of_le μ (fun _ g => R.effect g)
    (fun x g => R.effect g * (B x).effect (ev x g)) (fun x g => R.effect g * T x (ev x g))
    ψ (2 * eta) (2 * d1 + 2 * d2) hinsert
    ((hlift _ _).trans (opFamilyDistSq_le_of_le_of_le μ _ _ T ψ d1 d2 hself horder))
  convert h using 1; ring

namespace CombinedPointsWitness

theorem ordered_dist_le {P : AdmissibleParams} {ε δQ : ℝ}
    {S : ProjectiveSetting P ε} (points : CombinedPointsWitness S δQ)
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (p1 p2 : Placement) (hopposite : p1.IsOpposite p2)
    (R : Measurement Γ (S.ExpandedLocalSpace p1.side))
    (hR : Measurement.IsProjective R) (ev : ExtendedPointQuestion P → Γ → PauliScalar P)
    (eta : ℝ)
    (hpoint : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
      (fun x a => S.place p1 ((R.postprocess (ev x)).effect a))
      (fun x a => S.place p2
        ((points.extendedQ p2.side x.1.1 x.1.2 x.2.1 x.2.2).effect a)) S.psiHat ≤ eta) :
    (opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
      (fun _ g => S.place p1 (R.effect g))
      (fun x g => S.place p1 (R.effect g) * S.place p2
        (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
            x.2.1 * ab.1 + x.2.2 * ab.2 = ev x g),
          (S.pointMeasExp p2.side .X x.1.1).effect ab.1 *
            (S.pointMeasExp p2.side .Z x.1.2).effect ab.2)) S.psiHat ≤
        4 * eta + 8 * δQ) ∧
    (opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
      (fun _ g => S.place p1 (R.effect g))
      (fun x g => S.place p1 (R.effect g) * S.place p2
        (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
            x.2.1 * ab.1 + x.2.2 * ab.2 = ev x g),
          (S.pointMeasExp p2.side .Z x.1.2).effect ab.2 *
            (S.pointMeasExp p2.side .X x.1.1).effect ab.1)) S.psiHat ≤
        4 * eta + 8 * δQ) := by
  classical
  let A (x : ExtendedPointQuestion P) := S.placedMeasurement p1 (points.extendedQ p1.side x.1.1 x.1.2 x.2.1 x.2.2)
  let B (x : ExtendedPointQuestion P) := S.placedMeasurement p2 (points.extendedQ p2.side x.1.1 x.1.2 x.2.1 x.2.2)
  have hpoint' : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
      (fun x a => ((S.placedMeasurement p1 R).postprocess (ev x)).effect a) (fun x a => (B x).effect a) S.psiHat ≤ eta := by
    simpa only [Measurement.postprocess_effect, ProjectiveSetting.placedMeasurement_effect,
      ProjectiveSetting.place_finsetSum, B] using hpoint
  have hself : opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
      (fun x a => (B x).effect a) (fun x a => (A x).effect a) S.psiHat ≤ δQ := by
    rw [opFamilyDistSq_symm]; exact (extendedQ_spec points).2.1 p1 p2 hopposite
  have hbound := projective_refinement_ordered_dist_le (uniformDistribution (ExtendedPointQuestion P))
    (S.placedMeasurement p1 R) (S.placedMeasurement_isProjective p1 R hR) ev A B
  exact ⟨by simpa only [ProjectiveSetting.placedMeasurement_effect,
      show 4 * eta + 4 * δQ + 4 * δQ = 4 * eta + 8 * δQ by ring] using
      hbound _ S.psiHat eta δQ δQ hpoint' hself ((extendedQ_spec points).2.2.1 p1 p2 hopposite),
    by simpa only [ProjectiveSetting.placedMeasurement_effect,
      show 4 * eta + 4 * δQ + 4 * δQ = 4 * eta + 8 * δQ by ring] using
      hbound _ S.psiHat eta δQ δQ hpoint' hself ((extendedQ_spec points).2.2.2 p1 p2 hopposite)⟩

end CombinedPointsWitness

private def recoverCombinedPair {K : Type*} [CommSemiring K] {m : ℕ}
    (p : MvPolynomial (Fin (2 * m + 2)) K) :
    MvPolynomial (Fin m) K × MvPolynomial (Fin m) K :=
  (MvPolynomial.eval₂ MvPolynomial.C (fun i => match finCombineEquiv m i with
    | .inl (.inl c) => MvPolynomial.X c | .inl (.inr _) => 0 | .inr s => if s = 0 then 1 else 0) p,
   MvPolynomial.eval₂ MvPolynomial.C (fun i => match finCombineEquiv m i with
    | .inl (.inl _) => 0 | .inl (.inr c) => MvPolynomial.X c | .inr s => if s = 1 then 1 else 0) p)

def combinedPolyEmbedding (P : AdmissibleParams) :
    PolyPair P ↪ MIPStarRE.LDT.Preliminaries.polyFunc (2 * P.m + 2) (PauliScalar P) P.d where
  toFun pair := ⟨combinePoly pair.1.1 pair.2.1, combinePoly_mem_polyFunc P.hd pair.1.2 pair.2.2⟩
  inj' a b heq := by
    have h : (a.1.1, a.2.1) = (b.1.1, b.2.1) := by
      have hrec (p q : MvPolynomial (Fin P.m) (PauliScalar P)) :
          recoverCombinedPair (combinePoly p q) = (p, q) := by
        simp [recoverCombinedPair, combinePoly, MvPolynomial.eval₂_rename,
          embX, embZ, alphaVar, betaVar, Function.comp_def, MvPolynomial.eval₂_eta]
      simpa only [hrec] using congrArg recoverCombinedPair (congrArg Subtype.val heq)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem combinedPolyEmbedding_eval (P : AdmissibleParams)
    (u : Fin (2 * P.m + 2) → PauliScalar P) (pair : PolyPair P) :
    MvPolynomial.eval u (combinedPolyEmbedding P pair).1 =
      u (alphaVar P.m) * evalAt .X (projX u) pair + u (betaVar P.m) * evalAt .Z (projZ u) pair := by
  change MvPolynomial.eval u (combinePoly pair.1.1 pair.2.1) = _; rw [combinePoly_eval]; rfl

def combinedPairSubmeasurement (P : AdmissibleParams)
    {carrier : Type*} [Fintype carrier] [DecidableEq carrier]
    (measurement : Quantum.Measurement
      (MIPStarRE.LDT.Preliminaries.polyFunc (2 * P.m + 2) (PauliScalar P) P.d) carrier) :
    Quantum.Submeasurement (PolyPair P) carrier where
  effect pair := measurement.effect (combinedPolyEmbedding P pair)
  pos _ := measurement.pos _
  sum_le_one := by
    classical
    rw [← Finset.sum_image fun _ _ _ _ h => (combinedPolyEmbedding P).injective h]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => measurement.pos _).trans measurement.sum_le_one

def completedPairMeasurement (P : AdmissibleParams)
    {carrier : Type*} [Fintype carrier] [DecidableEq carrier]
    (measurement : Quantum.Measurement
      (MIPStarRE.LDT.Preliminaries.polyFunc (2 * P.m + 2) (PauliScalar P) P.d) carrier)
    (completionPair : PolyPair P) : Quantum.Measurement (PolyPair P) carrier :=
  measurement.postprocess (Function.extend (combinedPolyEmbedding P) id fun _ => completionPair)

theorem completedPairMeasurement_effect (P : AdmissibleParams)
    {carrier : Type*} [Fintype carrier] [DecidableEq carrier]
    (measurement : Quantum.Measurement
      (MIPStarRE.LDT.Preliminaries.polyFunc (2 * P.m + 2) (PauliScalar P) P.d) carrier)
    (completionPair pair : PolyPair P) :
    (completedPairMeasurement P measurement completionPair).effect pair =
      (combinedPairSubmeasurement P measurement).effect pair +
        if pair = completionPair then 1 - (combinedPairSubmeasurement P measurement).total else 0 := by
  classical
  have himg : Finset.univ.filter (· ∈ Set.range (combinedPolyEmbedding P)) =
      Finset.univ.image (combinedPolyEmbedding P) := by ext x; simp
  rw [completedPairMeasurement, Quantum.Measurement.postprocess_effect, Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range (combinedPolyEmbedding P)),
    himg, Finset.sum_image fun _ _ _ _ h => (combinedPolyEmbedding P).injective h]
  simp_rw [(combinedPolyEmbedding P).injective.extend_apply, id_eq]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ pair)]
  congr 1
  have hbad : (∑ p ∈ Finset.univ.filter (· ∉ Set.range (combinedPolyEmbedding P)),
      if Function.extend (combinedPolyEmbedding P) id (fun _ => completionPair) p = pair then
        measurement.effect p else 0) =
      if pair = completionPair then
        ∑ p ∈ Finset.univ.filter (· ∉ Set.range (combinedPolyEmbedding P)), measurement.effect p else 0 := by
    by_cases h : pair = completionPair
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Function.extend_apply' _ _ _ (Finset.mem_filter.mp hp).2, if_pos h.symm]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun p hp => by
        rw [Function.extend_apply' _ _ _ (Finset.mem_filter.mp hp).2, if_neg (Ne.symm h)]
  rw [hbad]
  split_ifs
  · have htot : (combinedPairSubmeasurement P measurement).total =
        ∑ p ∈ Finset.univ.filter (· ∈ Set.range (combinedPolyEmbedding P)), measurement.effect p := by
      change ∑ pair, measurement.effect (combinedPolyEmbedding P pair) = _
      rw [himg, Finset.sum_image fun _ _ _ _ h => (combinedPolyEmbedding P).injective h]
    rw [htot, ← measurement.sum_eq_one]
    exact (sub_eq_iff_eq_add.mpr ((Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ Set.range (combinedPolyEmbedding P)) measurement.effect).symm.trans (add_comm _ _))).symm
  · rfl

theorem completedPairMeasurement_projective (P : AdmissibleParams)
    {carrier : Type*} [Fintype carrier] [DecidableEq carrier]
    (measurement : Quantum.Measurement
      (MIPStarRE.LDT.Preliminaries.polyFunc (2 * P.m + 2) (PauliScalar P) P.d) carrier)
    (hprojective : Measurement.IsProjective measurement) (completionPair : PolyPair P) :
    Measurement.IsProjective (completedPairMeasurement P measurement completionPair) :=
  SandwichProduct.postprocess_isProjective measurement hprojective _

end

end MIPStarRE.QPBT
