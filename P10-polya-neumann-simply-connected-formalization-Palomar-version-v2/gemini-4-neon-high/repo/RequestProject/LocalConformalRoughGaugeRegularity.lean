module

public import RequestProject.RoughVekuaTransport
public import RequestProject.PhysicalDrivenReconstruction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Metric
open AbsolutelyContinuousOnInterval
open scoped Topology ComplexConjugate InnerProductSpace

local instance roughGaugeTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "μB" => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

private theorem roughGauge_c1_ac {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    AbsolutelyContinuousOnInterval f 0 (2 * Real.pi) := by
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (convex_Icc 0 (2 * Real.pi)) isCompact_Icc
  exact LipschitzOnWith.absolutelyContinuousOnInterval (by simpa only [uIcc_of_le Real.two_pi_pos.le] using hK)

private theorem roughGauge_continuous_memLp {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 (2 * Real.pi))) : MemLp f 2 μB := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => hC θ (Ioc_subset_Icc_self hθ))

private theorem roughGauge_continuous_mul_memLp {a f : ℝ → ℂ} (ha : Continuous a) (hf : MemLp f 2 μB) :
    MemLp (fun θ => a θ * f θ) 2 μB := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  refine hf.of_le_mul (c := C) (ha.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  change ‖a θ * f θ‖ ≤ C * ‖f θ‖; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC θ (Ioc_subset_Icc_self hθ)) (norm_nonneg _)

section GenuineGauge

variable {γ : ℝ → ℂ} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}

private theorem scaledRow_zero_split (p : BoundaryL2) (m α : ℂ) (θ : ℝ) :
    physicalDrivenScaledRow E (roughVekuaDrivenVector γ E W p m α) 0 θ =
      -Complex.I * p θ + physicalDrivenScaledRow E (roughVekuaRegularCorrection γ E W p m α) 0 θ := by
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [physicalDrivenScaledRow, pow_zero, one_mul, physicalDrivenRow, if_true, roughVekuaDrivenVector,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_coord, mul_one]
  field_simp [hs0]

private theorem scaledRow_succ_eq (p : BoundaryL2) (m α : ℂ) (n : ℕ) (θ : ℝ) :
    physicalDrivenScaledRow E (roughVekuaDrivenVector γ E W p m α) (n + 1) θ =
      physicalDrivenScaledRow E (roughVekuaRegularCorrection γ E W p m α) (n + 1) θ := by
  simp only [physicalDrivenScaledRow, physicalDrivenRow, Nat.succ_ne_zero, if_false, roughVekuaDrivenVector_positive_coord]

private theorem partial_succ_eq (p : BoundaryL2) (m α : ℂ) (j N : ℕ) (θ : ℝ) :
    physicalDrivenGaugePartial γ E (roughVekuaDrivenVector γ E W p m α) (j + 1) N θ =
      physicalDrivenGaugePartial γ E (roughVekuaRegularCorrection γ E W p m α) (j + 1) N θ :=
  Finset.sum_congr rfl fun l _ => by simp only [physicalDrivenGaugeTerm, ← Nat.add_assoc, scaledRow_succ_eq]

theorem roughVekuaGauge_zero_split (p : BoundaryL2) (m α : ℂ) (θ : ℝ) :
    physicalDrivenGauge γ E (roughVekuaDrivenVector γ E W p m α) 0 θ =
      -Complex.I * p θ + physicalDrivenGauge γ E (roughVekuaRegularCorrection γ E W p m α) 0 θ := by
  have hs := (summable_norm_physicalDrivenGaugeTerm γ E (roughVekuaDrivenVector γ E W p m α) 0 θ).of_norm
  have ht := (summable_norm_physicalDrivenGaugeTerm γ E (roughVekuaRegularCorrection γ E W p m α) 0 θ).of_norm
  rw [physicalDrivenGauge, hs.tsum_eq_zero_add, physicalDrivenGauge, ht.tsum_eq_zero_add,
    show (fun l : ℕ => physicalDrivenGaugeTerm γ E (roughVekuaDrivenVector γ E W p m α) 0 (l + 1) θ) =
      fun l => physicalDrivenGaugeTerm γ E (roughVekuaRegularCorrection γ E W p m α) 0 (l + 1) θ from
      funext fun l => by simp only [physicalDrivenGaugeTerm, Nat.add_zero, scaledRow_succ_eq]]
  simp only [physicalDrivenGaugeTerm, physicalDrivenPower, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, Nat.zero_add, scaledRow_zero_split]; ring

variable {K : NNReal} (hK : LipschitzWith K γ) (hγ : ContDiff ℝ 1 γ) (hW : IsTransport γ E W)

include hK hγ hW in
theorem roughVekuaGauge_regular_memLp (p : BoundaryL2) (m α : ℂ) (j : ℕ) :
    MemLp (physicalDrivenGauge γ E (roughVekuaRegularCorrection γ E W p m α) j) 2 μB :=
  roughGauge_continuous_memLp (physicalDrivenGauge_continuousOn γ hγ.continuous E _
    (roughVekuaRegularCorrection_continuousOn hK hγ hW p m α) j)

include hK hγ hW in
theorem roughVekuaGauge_zero_memLp (p : BoundaryL2) (m α : ℂ) :
    MemLp (physicalDrivenGauge γ E (roughVekuaDrivenVector γ E W p m α) 0) 2 μB :=
  MemLp.ae_eq (Eventually.of_forall fun θ => by
    change (-Complex.I) * (p θ) + physicalDrivenGauge γ E (roughVekuaRegularCorrection γ E W p m α) 0 θ = _
    rw [roughVekuaGauge_zero_split]) (((Lp.memLp p).const_smul (-Complex.I)).add (roughVekuaGauge_regular_memLp hK hγ hW p m α 0))

include hK hγ hW in
private theorem regular_partial_ac (p : BoundaryL2) (m α : ℂ) (j N : ℕ) :
    AbsolutelyContinuousOnInterval (physicalDrivenGaugePartial γ E (roughVekuaRegularCorrection γ E W p m α) j N) 0 (2 * Real.pi) := by
  have hrow (n : ℕ) : AbsolutelyContinuousOnInterval (physicalDrivenScaledRow E (roughVekuaRegularCorrection γ E W p m α) n) 0 (2 * Real.pi) := by
    have hc := absolutelyContinuousOnInterval_clm_comp (innerSL ℂ (basisVec n)) (roughVekuaRegularCorrection_absolutelyContinuous hK hγ hW p m α)
    by_cases hn : n = 0
    · subst n; convert hc.const_smul (Real.sqrt 2 : ℂ) using 1 <;>
        ext θ <;> simp only [physicalDrivenScaledRow, physicalDrivenRow, pow_zero, one_mul, if_true, innerSL_apply_apply, inner_basisVec, smul_eq_mul]
    · convert hc.const_smul (physicalDrivenQ E ^ n) using 1 <;>
        ext θ <;> simp only [physicalDrivenScaledRow, physicalDrivenRow, hn, if_false, innerSL_apply_apply, inner_basisVec, smul_eq_mul]
  have ht (l : ℕ) : AbsolutelyContinuousOnInterval (physicalDrivenGaugeTerm γ E (roughVekuaRegularCorrection γ E W p m α) j l) 0 (2 * Real.pi) := by
    have hp : ContDiff ℝ 1 (physicalDrivenPower γ l) := by
      unfold physicalDrivenPower physicalDrivenCentered; exact ((hγ.sub contDiff_const).neg.pow l).div_const _
    unfold physicalDrivenGaugeTerm
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using (roughGauge_c1_ac hp).smul (hrow (l + j))
  induction N with
  | zero => rw [show physicalDrivenGaugePartial γ E (roughVekuaRegularCorrection γ E W p m α) j 0 = _ from funext fun _ => Finset.sum_range_one _]; exact ht 0
  | succ N ih =>
    rw [show physicalDrivenGaugePartial γ E (roughVekuaRegularCorrection γ E W p m α) j (N + 1) = fun θ =>
      physicalDrivenGaugePartial γ E (roughVekuaRegularCorrection γ E W p m α) j N θ +
        physicalDrivenGaugeTerm γ E (roughVekuaRegularCorrection γ E W p m α) j (N + 1) θ from funext fun _ => Finset.sum_range_succ _ _]
    exact ih.add (ht (N + 1))

include hK hγ hW in
theorem roughVekuaGauge_physicalMoment_eq_zero (hE : 0 < E) (p : BoundaryL2) (m α : ℂ)
    (hα : roughVekuaRegularCorrection γ E W p m α (2 * Real.pi) = α • basisVec 0) (j k : ℕ) :
    physicalDrivenMoment γ E (roughVekuaDrivenVector γ E W p m α) j k = 0 := by
  let f := roughVekuaDrivenVector γ E W p m α
  let v := roughVekuaRegularCorrection γ E W p m α
  have hv := roughVekuaRegularCorrection_continuousOn hK hγ hW p m α
  have hpart_zero (N : ℕ) (θ : ℝ) : physicalDrivenGaugePartial γ E f 0 N θ = -Complex.I * p θ + physicalDrivenGaugePartial γ E v 0 N θ := by
    induction N with
    | zero => simpa [physicalDrivenGaugePartial, physicalDrivenGaugeTerm, physicalDrivenPower] using scaledRow_zero_split p m α θ
    | succ N ih =>
      simp only [physicalDrivenGaugePartial, Finset.sum_range_succ] at ih ⊢
      rw [ih]; simp only [physicalDrivenGaugeTerm, Nat.add_zero]
      rw [scaledRow_succ_eq (γ := γ) (E := E) (W := W)]; ring
  have hrec : ∀ j' k', physicalDrivenQ E ^ 2 * physicalDrivenMoment γ E f j' k' +
      (k' : ℂ) * physicalDrivenMoment γ E f (j' + 1) (k' - 1) = 0 := fun j' k' => by
    have hpart_rec (N : ℕ) : physicalDrivenQ E ^ 2 * physicalDrivenMomentPartial γ E f j' N k' +
        (k' : ℂ) * physicalDrivenMomentPartial γ E f (j' + 1) N (k' - 1) = -physicalDrivenTailMoment γ E f j' N k' := by
      have hderiv : ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt (physicalDrivenGaugePartial γ E f (j' + 1) N)
          (physicalDrivenQ E ^ 2 * conj (deriv γ θ) * physicalDrivenGaugePartial γ E f j' N θ +
            deriv γ θ * physicalDrivenPower γ N θ * physicalDrivenScaledRow E f (N + j' + 2) θ) θ := by
        induction N with
        | zero =>
          filter_upwards [roughVekuaDrivenScaledRow_succ_ae_hasDerivAt hK hγ hW p m α j'] with θ hθ hmem
          rw [show physicalDrivenGaugePartial γ E f (j' + 1) 0 = physicalDrivenScaledRow E f (j' + 1) from
            funext fun _ => by simp [physicalDrivenGaugePartial, physicalDrivenGaugeTerm, physicalDrivenPower]]
          refine (hθ hmem).congr_deriv ?_
          simp [physicalDrivenGaugePartial, physicalDrivenGaugeTerm, physicalDrivenPower]; ring
        | succ N ih =>
          filter_upwards [ih, roughVekuaDrivenScaledRow_succ_ae_hasDerivAt hK hγ hW p m α (N + j' + 1)] with θ hθ hd hmem
          have he (l : ℕ) : physicalDrivenGaugePartial γ E f l (N + 1) = fun s =>
              physicalDrivenGaugePartial γ E f l N s + physicalDrivenGaugeTerm γ E f l (N + 1) s := funext fun _ => Finset.sum_range_succ _ _
          rw [he, show (fun s => physicalDrivenGaugePartial γ E f (j' + 1) N s + physicalDrivenGaugeTerm γ E f (j' + 1) (N + 1) s) =
            fun s => physicalDrivenGaugePartial γ E f (j' + 1) N s +
              physicalDrivenPower γ (N + 1) s * physicalDrivenScaledRow E f (N + j' + 1 + 1) s from
            funext fun s => by simp only [physicalDrivenGaugeTerm]; rw [show N + 1 + (j' + 1) = N + j' + 1 + 1 by omega]]
          refine ((hθ hmem).add ((physicalDrivenPower_hasDerivAt_succ hγ N θ).mul (hd hmem))).congr_deriv ?_
          rw [he]; simp only [physicalDrivenGaugeTerm]
          dsimp only [f]
          rw [show N + 1 + j' = N + j' + 1 by omega, show N + j' + 1 + 1 = N + j' + 2 by omega]; ring
      let z : ℝ → ℂ := fun θ => conj (physicalDrivenCentered γ θ)
      let s := physicalDrivenGaugePartial γ E f (j' + 1) N
      let a : ℝ → ℂ := fun θ => conj (deriv γ θ) * physicalDrivenGaugePartial γ E f j' N θ * z θ ^ k'
      let b : ℝ → ℂ := fun θ => conj (deriv γ θ) * s θ * z θ ^ (k' - 1)
      let t : ℝ → ℂ := fun θ => deriv γ θ * physicalDrivenPower γ N θ * physicalDrivenScaledRow E f (N + j' + 2) θ * z θ ^ k'
      let r : ℝ → ℂ := fun θ => physicalDrivenQ E ^ 2 * a θ + (k' : ℂ) * b θ + t θ
      have hz1 : ContDiff ℝ 1 z := Complex.conjCLE.contDiff.comp (hγ.sub contDiff_const)
      have hpmem (l : ℕ) : MemLp (physicalDrivenGaugePartial γ E f l N) 2 μB := by
        have hc := physicalDrivenGaugePartial_continuousOn γ hγ.continuous E v hv l N
        cases l with
        | zero => exact MemLp.ae_eq (Eventually.of_forall fun θ => (hpart_zero N θ).symm) (((Lp.memLp p).const_smul (-Complex.I)).add (roughGauge_continuous_memLp hc))
        | succ l => exact MemLp.ae_eq (Eventually.of_forall fun θ => (partial_succ_eq (γ := γ) (E := E) (W := W) p m α l N θ).symm) (roughGauge_continuous_memLp hc)
      have ha : MemLp a 2 μB :=
        (roughGauge_continuous_mul_memLp ((Complex.continuous_conj.comp hγ.continuous_deriv_one).mul (hz1.continuous.pow k')) (hpmem j')).ae_eq
          (Eventually.of_forall fun θ => by simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, a]; ring)
      have hb : MemLp b 2 μB :=
        (roughGauge_continuous_mul_memLp ((Complex.continuous_conj.comp hγ.continuous_deriv_one).mul (hz1.continuous.pow (k' - 1))) (hpmem (j' + 1))).ae_eq
          (Eventually.of_forall fun θ => by simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, b, s]; ring)
      have ht : MemLp t 2 μB := by
        have hp : Continuous (physicalDrivenPower γ N) := by
          unfold physicalDrivenPower physicalDrivenCentered; exact ((hγ.continuous.sub continuous_const).neg.pow N).div_const _
        have hcont : ContinuousOn t (Icc 0 (2 * Real.pi)) := by
          refine ((((hγ.continuous_deriv_one.mul hp).continuousOn.mul
            ((continuousOn_const (c := physicalDrivenQ E ^ (N + j' + 2))).mul
              (physicalDrivenRow_continuousOn v hv (N + j' + 2)))).mul (hz1.continuous.pow k').continuousOn)).congr fun θ _ => ?_
          simp only [t, Pi.mul_apply, Pi.pow_apply, physicalDrivenScaledRow]
          rw [show physicalDrivenRow f (N + j' + 2) θ = physicalDrivenRow v (N + j' + 2) θ by
            simp only [physicalDrivenRow, Nat.succ_ne_zero, ite_false, f, v, roughVekuaDrivenVector_positive_coord]]
        exact roughGauge_continuous_memLp hcont
      have hr : MemLp r 2 μB := by
        simpa only [r, smul_eq_mul, Pi.add_def, Pi.smul_def] using ((ha.const_smul (physicalDrivenQ E ^ 2)).add (hb.const_smul (k' : ℂ))).add ht
      have hsz' : AbsolutelyContinuousOnInterval (fun θ => s θ * z θ ^ k') 0 (2 * Real.pi) := by
        have hsac : AbsolutelyContinuousOnInterval s 0 (2 * Real.pi) := by
          rw [show s = physicalDrivenGaugePartial γ E v (j' + 1) N from funext (partial_succ_eq (γ := γ) (E := E) (W := W) p m α j' N)]
          exact regular_partial_ac hK hγ hW p m α (j' + 1) N
        simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using hsac.smul (roughGauge_c1_ac (hz1.pow k'))
      have hd : ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt (fun θ => s θ * z θ ^ k') (r θ) θ := by
        filter_upwards [hderiv] with θ hθ hmem
        have hdz : HasDerivAt z (conj (deriv γ θ)) θ := by
          simpa only [z, physicalDrivenCentered, Complex.star_def] using ((hγ.differentiable_one θ).hasDerivAt.sub_const (γ 0)).star
        convert (hθ hmem).mul (hdz.pow k') using 1; dsimp only [r, a, b, t, s]; simp only [Pi.pow_apply]; ring
      have he := eq_add_intervalIntegral_of_ac_ae_hasDerivAt Real.two_pi_pos.le hsz'
        (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hr.integrable (by norm_num)) hd (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩
      have hs0 : s 0 = 0 := Finset.sum_eq_zero fun l _ => by
        rw [physicalDrivenGaugeTerm, show l + (j' + 1) = (l + j') + 1 by omega, physicalDrivenScaledRow, roughVekuaDrivenRow_succ_zero hW]; simp
      have hsT : s (2 * Real.pi) = 0 := Finset.sum_eq_zero fun l _ => by
        rw [physicalDrivenGaugeTerm, show l + (j' + 1) = (l + j') + 1 by omega, physicalDrivenScaledRow, roughVekuaDrivenRow_succ_endpoint p m α hα]; simp
      simp only [hs0, hsT, zero_mul, zero_add] at he
      have hia := intervalIntegrable_boundary_of_memLp a ha
      have hib := intervalIntegrable_boundary_of_memLp b hb
      have hit := intervalIntegrable_boundary_of_memLp t ht
      dsimp only [r] at he
      rw [intervalIntegral.integral_add ((hia.const_mul _).add (hib.const_mul _)) hit,
        intervalIntegral.integral_add (hia.const_mul _) (hib.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
      exact eq_neg_of_add_eq_zero_left he.symm
    have hmtend : ∀ l m', Tendsto (fun N => physicalDrivenMomentPartial γ E f l N m') atTop (𝓝 (physicalDrivenMoment γ E f l m')) := fun l m' => by
      cases l with
      | succ l =>
        have he (N : ℕ) : physicalDrivenMomentPartial γ E f (l + 1) N m' = physicalDrivenMomentPartial γ E v (l + 1) N m' :=
          intervalIntegral.integral_congr fun θ _ => by rw [partial_succ_eq p m α l N θ]
        have he' : physicalDrivenMoment γ E f (l + 1) m' = physicalDrivenMoment γ E v (l + 1) m' :=
          intervalIntegral.integral_congr fun θ _ => by
            rw [show physicalDrivenGauge γ E f (l + 1) θ = physicalDrivenGauge γ E v (l + 1) θ from
              tsum_congr fun r => by simp only [physicalDrivenGaugeTerm, ← Nat.add_assoc]; rw [scaledRow_succ_eq (γ := γ) (E := E) (W := W)]]
        simpa only [he, he'] using physicalDrivenMomentPartial_tendsto γ hγ E v hv (l + 1) m'
      | zero =>
        let w : ℝ → ℂ := fun θ => conj (deriv γ θ) * conj (physicalDrivenCentered γ θ) ^ m'
        let c : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * (-Complex.I * p θ)
        have hw : Continuous w := (Complex.continuous_conj.comp hγ.continuous_deriv_one).mul
          ((Complex.continuous_conj.comp (hγ.continuous.sub continuous_const)).pow m')
        have hi : IntervalIntegrable (fun θ => w θ * (-Complex.I * p θ)) volume 0 (2 * Real.pi) :=
          intervalIntegrable_boundary_of_memLp _ (((roughGauge_continuous_mul_memLp hw (Lp.memLp p)).const_smul (-Complex.I)).ae_eq
            (Eventually.of_forall fun θ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))
        have he (N : ℕ) : physicalDrivenMomentPartial γ E f 0 N m' = c + physicalDrivenMomentPartial γ E v 0 N m' := by
          have ht := intervalIntegrable_boundary_of_memLp _ (roughGauge_continuous_mul_memLp hw
            (roughGauge_continuous_memLp (physicalDrivenGaugePartial_continuousOn γ hγ.continuous E v hv 0 N)))
          rw [show physicalDrivenMomentPartial γ E f 0 N m' = ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * (-Complex.I * p θ) + w θ * physicalDrivenGaugePartial γ E v 0 N θ from
            intervalIntegral.integral_congr fun θ _ => by dsimp only [w]; rw [hpart_zero N θ]; ring,
            intervalIntegral.integral_add hi ht]
          exact congrArg (c + ·) (intervalIntegral.integral_congr fun θ _ => by dsimp only [physicalDrivenMomentPartial, w]; ring)
        have he' : physicalDrivenMoment γ E f 0 m' = c + physicalDrivenMoment γ E v 0 m' := by
          have ht := intervalIntegrable_boundary_of_memLp _ (roughGauge_continuous_mul_memLp hw (roughVekuaGauge_regular_memLp hK hγ hW p m α 0))
          rw [show physicalDrivenMoment γ E f 0 m' = ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * (-Complex.I * p θ) + w θ * physicalDrivenGauge γ E v 0 θ from
            intervalIntegral.integral_congr fun θ _ => by dsimp only [w]; rw [roughVekuaGauge_zero_split p m α θ]; ring,
            intervalIntegral.integral_add hi ht]
          exact congrArg (c + ·) (intervalIntegral.integral_congr fun θ _ => by dsimp only [physicalDrivenMoment, w]; ring)
        simpa only [he, he'] using (physicalDrivenMomentPartial_tendsto γ hγ E v hv 0 m').const_add c
    have htail : Tendsto (fun N => physicalDrivenTailMoment γ E f j' N k') atTop (𝓝 0) := by
      have he (N : ℕ) : physicalDrivenTailMoment γ E f j' N k' = physicalDrivenTailMoment γ E v j' N k' :=
        intervalIntegral.integral_congr fun θ _ => by
          change deriv γ θ * physicalDrivenPower γ N θ * physicalDrivenScaledRow E f (N + j' + 2) θ * _ = _
          rw [scaledRow_succ_eq p m α (N + j' + 1) θ]
      simpa only [he] using physicalDrivenTailMoment_tendsto_zero γ hγ E v hv j' k'
    exact tendsto_nhds_unique (((hmtend j' k').const_mul _).add ((hmtend (j' + 1) (k' - 1)).const_mul _))
      (by simpa only [hpart_rec, neg_zero] using htail.neg)
  induction k generalizing j with
  | zero =>
    have h := hrec j 0; simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (physicalDrivenQ_sq_ne_zero hE)
  | succ k ih =>
    have h := hrec j (k + 1); rw [Nat.add_sub_cancel, ih (j + 1), mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (physicalDrivenQ_sq_ne_zero hE)

include hK hγ hW in
theorem roughVekuaGauge_regular_isSobolevSeq_one (p : BoundaryL2) (m α : ℂ)
    (hα : roughVekuaRegularCorrection γ E W p m α (2 * Real.pi) = α • basisVec 0) :
    IsSobolevSeq 1 (fourierCoeffOn Real.two_pi_pos (physicalDrivenGauge γ E (roughVekuaRegularCorrection γ E W p m α) 0)) := by
  classical
  let v := roughVekuaRegularCorrection γ E W p m α
  have hv := roughVekuaRegularCorrection_continuousOn hK hγ hW p m α
  let regDeriv : ℝ → ℂ := fun θ => physicalDrivenGaugeZeroContinuousPart γ E v θ - Complex.I * m -
    Complex.I * physicalDrivenQ E ^ 2 * conj (deriv γ θ) * physicalDrivenPower γ 1 θ * p θ
  have hhp1 : Continuous (physicalDrivenPower γ 1) := by
    unfold physicalDrivenPower physicalDrivenCentered; exact ((hγ.continuous.sub continuous_const).neg.pow 1).div_const _
  have hco : Continuous (fun θ => Complex.I * physicalDrivenQ E ^ 2 * conj (deriv γ θ) * physicalDrivenPower γ 1 θ) :=
    (continuous_const.mul (Complex.continuous_conj.comp hγ.continuous_deriv_one)).mul hhp1
  have hdm : MemLp regDeriv 2 μB :=
    ((roughGauge_continuous_memLp (physicalDrivenGaugeZeroContinuousPart_continuousOn hγ E v hv)).sub (memLp_const _)).sub
      (roughGauge_continuous_mul_memLp hco (Lp.memLp p))
  have h0deriv : ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt (physicalDrivenScaledRow E v 0)
      (2 * deriv γ θ * physicalDrivenScaledRow E v 1 θ - Complex.I * m) θ := by
    filter_upwards [roughVekuaRegularCorrection_ae_hasDerivAt hK hγ hW p m α] with θ hθ hmem
    have hd := (((innerSL ℂ (basisVec 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ (hθ hmem)).const_mul (Real.sqrt 2 : ℂ)
    change HasDerivAt (fun t => (Real.sqrt 2 : ℂ) * ⟪basisVec 0, v t⟫_ℂ)
      ((Real.sqrt 2 : ℂ) * ⟪basisVec 0, transportCoeff γ E θ (v θ) + (-(Complex.I / (Real.sqrt 2 : ℂ))) • roughVekuaRegularForce γ E p m θ⟫_ℂ) θ at hd
    rw [roughVekuaRegularCorrection_derivative_eq_transportCoeff] at hd; simp only [inner_basisVec] at hd
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [show physicalDrivenScaledRow E v 0 = fun t => (Real.sqrt 2 : ℂ) * (v t : ℕ → ℂ) 0 from
      funext fun _ => by simp only [physicalDrivenScaledRow, physicalDrivenRow, pow_zero, one_mul, if_true]]
    refine hd.congr_deriv ?_
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_coord, if_true, mul_one]
    rw [transportCoeff_apply_coord, shiftN_apply_zero, roughVekuaDrivenVector_positive_coord]
    simp only [physicalDrivenScaledRow, physicalDrivenRow, pow_one, Nat.one_ne_zero, if_false, shiftWeight, if_true, mul_zero, add_zero]
    unfold physicalDrivenQ; field_simp [hs0]; rw [hs]; ring
  have hpos_deriv (n : ℕ) : ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt (physicalDrivenScaledRow E v (n + 1))
      (deriv γ θ * physicalDrivenScaledRow E v (n + 2) θ + physicalDrivenQ E ^ 2 * conj (deriv γ θ) *
        ((if n = 0 then -Complex.I * p θ else 0) + physicalDrivenScaledRow E v n θ)) θ := by
    filter_upwards [roughVekuaDrivenScaledRow_succ_ae_hasDerivAt hK hγ hW p m α n] with θ hθ hmem
    rw [funext (scaledRow_succ_eq (γ := γ) (E := E) (W := W) p m α n)] at hθ
    convert hθ hmem using 1
    cases n with
    | zero => rw [scaledRow_succ_eq (γ := γ) (E := E) (W := W), scaledRow_zero_split]; rfl
    | succ n =>
      simp only [Nat.succ_ne_zero, if_false, zero_add]
      rw [show n + 1 + 2 = (n + 2) + 1 by omega,
        scaledRow_succ_eq (γ := γ) (E := E) (W := W) p m α (n + 2),
        scaledRow_succ_eq (γ := γ) (E := E) (W := W) p m α n]
  have hpart_deriv (N : ℕ) : ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt (physicalDrivenGaugePartial γ E v 0 (N + 1))
      (deriv γ θ * physicalDrivenScaledRow E v 1 θ - Complex.I * m + deriv γ θ * physicalDrivenGaugeTerm γ E v 1 (N + 1) θ +
        physicalDrivenQ E ^ 2 * conj (deriv γ θ) * ∑ l ∈ Finset.range (N + 1), physicalDrivenShiftedGaugeTerm γ E v l θ -
        Complex.I * physicalDrivenQ E ^ 2 * conj (deriv γ θ) * physicalDrivenPower γ 1 θ * p θ) θ := by
    induction N with
    | zero =>
      filter_upwards [h0deriv, hpos_deriv 0] with θ h0 h1 hmem
      convert (h0 hmem).add ((physicalDrivenPower_hasDerivAt_succ hγ 0 θ).mul (h1 hmem)) using 1
      · funext s; norm_num [physicalDrivenGaugePartial, Finset.sum_range_succ, physicalDrivenGaugeTerm,
          physicalDrivenShiftedGaugeTerm, physicalDrivenPower, physicalDrivenScaledRow, physicalDrivenRow, Nat.factorial]
      · norm_num [Finset.sum_range_succ, Finset.sum_range_zero]
        simp [physicalDrivenGaugeTerm, physicalDrivenShiftedGaugeTerm, physicalDrivenPower, physicalDrivenScaledRow, physicalDrivenRow, Nat.factorial]; ring
    | succ N ih =>
      filter_upwards [ih, hpos_deriv (N + 1)] with θ hθ hd hmem
      rw [show N + 1 + 1 = N + 2 by omega, show physicalDrivenGaugePartial γ E v 0 (N + 2) = fun t =>
        physicalDrivenGaugePartial γ E v 0 (N + 1) t + physicalDrivenGaugeTerm γ E v 0 (N + 2) t from funext fun _ => Finset.sum_range_succ _ _]
      convert (hθ hmem).add ((physicalDrivenPower_hasDerivAt_succ hγ (N + 1) θ).mul (hd hmem)) using 1
      · funext t; simp only [Pi.add_apply, Pi.mul_apply, physicalDrivenGaugeTerm]
      · rw [show N + 2 = (N + 1) + 1 by omega, Finset.sum_range_succ]
        simp only [physicalDrivenGaugeTerm, physicalDrivenShiftedGaugeTerm, Nat.succ_ne_zero, if_false, zero_add,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, physicalDrivenPower, physicalDrivenCentered, physicalDrivenScaledRow, physicalDrivenRow, Nat.factorial_succ]
        have hf : ((N + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N + 1)
        field_simp [hf]; ring
  let a : ℝ → ℂ := fun s => deriv γ s * physicalDrivenScaledRow E v 1 s - Complex.I * m -
    Complex.I * physicalDrivenQ E ^ 2 * conj (deriv γ s) * physicalDrivenPower γ 1 s * p s
  have ha : MemLp a 2 μB :=
    ((roughGauge_continuous_memLp (hγ.continuous_deriv_one.continuousOn.mul (continuousOn_const.mul (physicalDrivenRow_continuousOn v hv 1)))).sub
      (memLp_const _)).sub (roughGauge_continuous_mul_memLp hco (Lp.memLp p))
  have hprim : ∀ {θ}, θ ∈ Icc 0 (2 * Real.pi) → physicalDrivenGauge γ E v 0 θ = (Real.sqrt 2 : ℂ) * α + ∫ s in (0 : ℝ)..θ, regDeriv s := fun {θ} hθ => by
    have hsub : uIcc 0 θ ⊆ Icc 0 (2 * Real.pi) := by rw [uIcc_of_le hθ.1]; exact Icc_subset_Icc le_rfl hθ.2
    have hai : IntervalIntegrable a volume 0 θ :=
      (((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (ha.integrable (by norm_num))).mono_set hsub).intervalIntegrable
    have hpart_prim (N : ℕ) : physicalDrivenGaugePartial γ E v 0 (N + 1) θ = (Real.sqrt 2 : ℂ) * α + (∫ s in (0 : ℝ)..θ, a s) +
        (∫ s in (0 : ℝ)..θ, deriv γ s * physicalDrivenGaugeTerm γ E v 1 (N + 1) s) +
        physicalDrivenQ E ^ 2 * (∫ s in (0 : ℝ)..θ, conj (deriv γ s) * ∑ l ∈ Finset.range (N + 1), physicalDrivenShiftedGaugeTerm γ E v l s) := by
      let t : ℝ → ℂ := fun s => deriv γ s * physicalDrivenGaugeTerm γ E v 1 (N + 1) s
      let b : ℝ → ℂ := fun s => conj (deriv γ s) * ∑ l ∈ Finset.range (N + 1), physicalDrivenShiftedGaugeTerm γ E v l s
      have ht : ContinuousOn t (Icc 0 (2 * Real.pi)) := hγ.continuous_deriv_one.continuousOn.mul (physicalDrivenGaugeTerm_continuousOn γ hγ.continuous E v hv 1 (N + 1))
      have hb : ContinuousOn b (Icc 0 (2 * Real.pi)) := (Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn.mul
        (continuousOn_finset_sum _ fun l _ => physicalDrivenShiftedGaugeTerm_continuousOn γ hγ.continuous E v hv l)
      have hr : MemLp (fun s => a s + t s + physicalDrivenQ E ^ 2 * b s) 2 μB :=
        ((ha.add (roughGauge_continuous_memLp ht)).add ((roughGauge_continuous_memLp hb).const_smul (physicalDrivenQ E ^ 2))).ae_eq
          (Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      have he := eq_add_intervalIntegral_of_ac_ae_hasDerivAt (g := fun s => a s + t s + physicalDrivenQ E ^ 2 * b s)
        Real.two_pi_pos.le (regular_partial_ac hK hγ hW p m α 0 (N + 1))
        (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hr.integrable (by norm_num))
        (by filter_upwards [hpart_deriv N] with s hs hmem; convert hs hmem using 1; dsimp only [a, t, b]; ring) θ hθ
      have h0v : physicalDrivenGaugePartial γ E v 0 (N + 1) 0 = (Real.sqrt 2 : ℂ) * α := by
        have hinit (M : ℕ) : physicalDrivenGaugePartial γ E v 0 M 0 = (Real.sqrt 2 : ℂ) * α := by
          induction M with
          | zero => simp [physicalDrivenGaugePartial, physicalDrivenGaugeTerm, physicalDrivenPower, physicalDrivenScaledRow,
              physicalDrivenRow, roughVekuaRegularCorrection_zero hW, basisVec_coord, v]
          | succ M ih =>
            rw [physicalDrivenGaugePartial, Finset.sum_range_succ]; change physicalDrivenGaugePartial γ E v 0 M 0 + _ = _
            rw [ih]; simp [physicalDrivenGaugeTerm, physicalDrivenScaledRow, physicalDrivenRow, roughVekuaRegularCorrection_zero hW, basisVec_coord, v]
        exact hinit (N + 1)
      rw [h0v, intervalIntegral.integral_add (hai.add (ht.mono hsub).intervalIntegrable) ((hb.mono hsub).intervalIntegrable.const_mul _),
        intervalIntegral.integral_add hai (ht.mono hsub).intervalIntegrable, intervalIntegral.integral_const_mul] at he
      simpa only [a, t, b, add_assoc] using he
    let b : ℝ → ℂ := fun s => conj (deriv γ s) * physicalDrivenShiftedGauge γ E v s
    have hp : Tendsto (fun N : ℕ => physicalDrivenGaugePartial γ E v 0 (N + 1) θ) atTop (𝓝 (physicalDrivenGauge γ E v 0 θ)) := by
      simpa [physicalDrivenGaugePartial, physicalDrivenGauge, Function.comp_def] using
        ((summable_norm_physicalDrivenGaugeTerm γ E v 0 θ).of_norm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
    have ht := ((physicalDrivenGauge_weightedIntegral_hasSum_to γ hγ.continuous E v hv 1 (deriv γ) hγ.continuous_deriv_one.continuousOn hθ).summable.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
    have hs := physicalDrivenShiftedGauge_weightedIntegral_hasSum_to γ hγ.continuous E v hv (fun s => conj (deriv γ s))
      (Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn hθ
    have hbe (N : ℕ) : (∫ s in (0 : ℝ)..θ, conj (deriv γ s) * ∑ l ∈ Finset.range (N + 1), physicalDrivenShiftedGaugeTerm γ E v l s) =
        ∑ l ∈ Finset.range (N + 1), ∫ s in (0 : ℝ)..θ, conj (deriv γ s) * physicalDrivenShiftedGaugeTerm γ E v l s := by
      simp_rw [Finset.mul_sum]
      exact intervalIntegral.integral_finset_sum fun l _ =>
        (((Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn.mul
          (physicalDrivenShiftedGaugeTerm_continuousOn γ hγ.continuous E v hv l)).mono hsub).intervalIntegrable
    have hbt : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..θ, conj (deriv γ s) * ∑ l ∈ Finset.range (N + 1), physicalDrivenShiftedGaugeTerm γ E v l s) atTop (𝓝 (∫ s in (0 : ℝ)..θ, b s)) :=
      (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun N => (hbe N).symm)
    have hlim' : Tendsto (fun N : ℕ => (Real.sqrt 2 : ℂ) * α + (∫ s in (0 : ℝ)..θ, a s) +
        (∫ s in (0 : ℝ)..θ, deriv γ s * physicalDrivenGaugeTerm γ E v 1 (N + 1) s) +
        physicalDrivenQ E ^ 2 * (∫ s in (0 : ℝ)..θ, conj (deriv γ s) * ∑ l ∈ Finset.range (N + 1), physicalDrivenShiftedGaugeTerm γ E v l s))
        atTop (𝓝 ((Real.sqrt 2 : ℂ) * α + (∫ s in (0 : ℝ)..θ, a s) + physicalDrivenQ E ^ 2 * (∫ s in (0 : ℝ)..θ, b s))) := by
      simpa only [add_zero, Function.comp_apply] using
        ((tendsto_const_nhds (x := (Real.sqrt 2 : ℂ) * α + ∫ s in (0 : ℝ)..θ, a s)).add ht).add (hbt.const_mul (physicalDrivenQ E ^ 2))
    have hlim : physicalDrivenGauge γ E v 0 θ = (Real.sqrt 2 : ℂ) * α + (∫ s in (0 : ℝ)..θ, a s) + physicalDrivenQ E ^ 2 * (∫ s in (0 : ℝ)..θ, b s) :=
      tendsto_nhds_unique hp (hlim'.congr' (Eventually.of_forall fun N => (hpart_prim N).symm))
    have hbi : IntervalIntegrable b volume 0 θ :=
      (((Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn.mul (physicalDrivenShiftedGauge_continuousOn γ hγ.continuous E v hv)).mono hsub).intervalIntegrable
    rw [hlim, ← intervalIntegral.integral_const_mul, add_assoc, ← intervalIntegral.integral_add hai (hbi.const_mul _)]
    exact congrArg _ (intervalIntegral.integral_congr fun s _ => by dsimp only [a, b, regDeriv, physicalDrivenGaugeZeroContinuousPart]; ring)
  have hi := intervalIntegrable_boundary_of_memLp _ hdm
  have hac : AbsolutelyContinuousOnInterval (physicalDrivenGauge γ E v 0) 0 (2 * Real.pi) := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (Real.sqrt 2 : ℂ) * α) 0 (2 * Real.pi) := by
      simpa only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero] using (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ)) _ (𝓝 0))
    have hp := hconst.add (absolutelyContinuousOnInterval_intervalIntegral_banach hi (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨le_rfl, Real.two_pi_pos.le⟩))
    unfold AbsolutelyContinuousOnInterval at hp ⊢
    refine hp.congr' (by
      unfold Filter.EventuallyEq; rw [eventually_inf_principal]
      exact Eventually.of_forall fun B hB => Finset.sum_congr rfl fun i hi' => by
        have hx := (hB.1 i hi').1; have hy := (hB.1 i hi').2; rw [uIcc_of_le Real.two_pi_pos.le] at hx hy
        simp only [Pi.add_apply, hprim hx, hprim hy])
  have haed : ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt (physicalDrivenGauge γ E v 0) (regDeriv θ) θ := by
    filter_upwards [ae_hasDerivAt_intervalIntegral_banach Real.two_pi_pos.le hi] with θ hθ hmem
    refine ((hθ hmem).const_add ((Real.sqrt 2 : ℂ) * α)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht
    exact hprim (Ioo_subset_Icc_self ht)
  have hat_init {θ : ℝ} (hvv : v θ = α • basisVec 0) : physicalDrivenGauge γ E v 0 θ = (Real.sqrt 2 : ℂ) * α := by
    rw [physicalDrivenGauge, (summable_norm_physicalDrivenGaugeTerm γ E v 0 θ).of_norm.tsum_eq_zero_add,
      show (fun l : ℕ => physicalDrivenGaugeTerm γ E v 0 (l + 1) θ) = fun _ => (0 : ℂ) from
        funext fun _ => by simp [physicalDrivenGaugeTerm, physicalDrivenScaledRow, physicalDrivenRow, hvv, basisVec_coord],
      tsum_zero, add_zero]
    simp [physicalDrivenGaugeTerm, physicalDrivenPower, physicalDrivenScaledRow, physicalDrivenRow, hvv, basisVec_coord]
  exact isSobolevSeq_one_fourierCoeffOn_of_ac_ae_hasDerivAt hac hdm haed
    ((hat_init (roughVekuaRegularCorrection_zero hW p m α)).trans (hat_init hα).symm)

end GenuineGauge

end PolyaNeumann

end
